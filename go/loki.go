// Package loki is a Go binding to loki, a constraint solver written in Odin.
// It calls loki's C API (include/loki.h) through cgo, linked statically from
// lib/<os>_<arch>/libloki.a. Those archives are committed, built for
// linux/amd64 and linux/arm64 by scripts/build_go_lib.sh, so `go get` needs
// only a C compiler for cgo, not Odin.
//
// Solves take a context and Options: a limit or the context ending stops a
// solve, and an optimization then keeps the best solution so far. Rules
// (BeginRule) and assumptions (SolveAssuming) explain why a model is Unsat,
// hints (AddHint) give the search a place to start, and MinimizeLex ranks
// several goals.
//
// Boolean variables are Lits numbered from 1, and -x is the negation of x, as
// in DIMACS. Integer variables are IntVars, numbered separately from 0. Every
// error the library reports comes back as an *Error with the C code and the
// library's message.
//
// A Model is not safe for concurrent use. Separate models in separate
// goroutines are fine.
package loki

/*
#cgo CFLAGS: -I${SRCDIR}/include
#cgo linux,amd64 LDFLAGS: ${SRCDIR}/lib/linux_amd64/libloki.a
#cgo linux,arm64 LDFLAGS: ${SRCDIR}/lib/linux_arm64/libloki.a
#include <stdlib.h>
#include "loki.h"
*/
import "C"

import (
	"context"
	"errors"
	"fmt"
	"math"
	"runtime"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"
)

// Lit is a Boolean variable or its negation: x or -x.
type Lit int32

// IntVar is an integer variable of a Model.
type IntVar int32

// Result is what a solve found, with the C API's numbers.
type Result int32

const (
	Unknown Result = C.LOKI_UNKNOWN
	Sat     Result = C.LOKI_SAT
	Unsat   Result = C.LOKI_UNSAT
)

func (r Result) String() string {
	switch r {
	case Sat:
		return "Sat"
	case Unsat:
		return "Unsat"
	}
	return "Unknown"
}

// Op is how a sum is compared with its bound.
type Op int32

const (
	Le Op = C.LOKI_LE // at most k
	Ge Op = C.LOKI_GE // at least k
	Eq Op = C.LOKI_EQ // exactly k
)

// Error is an error reported by libloki. Code is the C API's LOKI_ERR_* number.
type Error struct {
	Code    int
	Message string
}

func (e *Error) Error() string { return e.Message }

// ErrClosed is returned by calls on a Model after Close.
var ErrClosed = errors.New("loki: the model is closed")

// Goal is an objective: the sum of Weights over the true Lits, plus the sum of
// Coefs times Vars. Nil Weights or Coefs mean 1 each.
type Goal struct {
	Lits    []Lit
	Weights []int64
	Vars    []IntVar
	Coefs   []int64
}

// live counts the models made and not yet freed; the tests check it.
var live atomic.Int64

// handle is a model's C pointer, named so the tests (which can't use cgo)
// can refer to it.
type handle = *C.loki_model

func cFree(h handle) { C.loki_model_free(h) }

// freeModel is loki_model_free. It's a variable so the tests can put a guard
// in front of it that catches a model freed twice, which would otherwise end
// the test run in a crash.
var freeModel = cFree

// newHook is called with each new handle; the tests use it (see freeModel).
var newHook = func(handle) {}

// freeHandle frees a model's C side. Close and the cleanup both use it.
func freeHandle(h handle) {
	freeModel(h)
	live.Add(-1)
}

// Model holds variables, constraints and the last solution. Call Close when
// done; a Model that is never closed is freed when the garbage collector
// finds it unreachable.
type Model struct {
	h       *C.loki_model
	cleanup runtime.Cleanup
}

// NewModel returns a new, empty model.
func NewModel() *Model {
	h := C.loki_model_new()
	if h == nil {
		panic("loki: out of memory")
	}
	newHook(h)
	live.Add(1)
	m := &Model{h: h}
	// The cleanup gets h, not m: whatever is passed here stays reachable
	// until the cleanup runs, so passing m would keep m alive forever.
	m.cleanup = runtime.AddCleanup(m, freeHandle, h)
	return m
}

// Close frees the model. Calling it again does nothing.
func (m *Model) Close() {
	if m.h == nil {
		return
	}
	// Stop first, so the cleanup can't free the same model a second time.
	m.cleanup.Stop()
	freeHandle(m.h)
	m.h = nil
}

// check turns a C return code into an error. It must be called before the
// model's next C call: the message belongs to the model and changes with it.
func (m *Model) check(code C.int32_t) (int32, error) {
	if code < 0 {
		return 0, &Error{Code: int(code), Message: C.GoString(C.loki_last_error(m.h))}
	}
	return int32(code), nil
}

// lits and the other converters pass a Go slice to C without copying. The
// pointer is only used during the call, and the elements hold no Go
// pointers, which is what cgo's pointer rules ask.
func lits(s []Lit) (*C.int32_t, C.int32_t, error) {
	if len(s) > 1<<31-1 {
		return nil, 0, fmt.Errorf("loki: %d literals don't fit in an int32", len(s))
	}
	if len(s) == 0 {
		return nil, 0, nil
	}
	return (*C.int32_t)(unsafe.Pointer(&s[0])), C.int32_t(len(s)), nil
}

func vars(s []IntVar) (*C.int32_t, C.int32_t, error) {
	if len(s) > 1<<31-1 {
		return nil, 0, fmt.Errorf("loki: %d variables don't fit in an int32", len(s))
	}
	if len(s) == 0 {
		return nil, 0, nil
	}
	return (*C.int32_t)(unsafe.Pointer(&s[0])), C.int32_t(len(s)), nil
}

// numbers passes weights or coefs; nil means 1 each (NULL). They must have
// one entry per term.
func numbers(s []int64, n C.int32_t, what string) (*C.int64_t, error) {
	if s == nil {
		return nil, nil
	}
	if len(s) != int(n) {
		return nil, fmt.Errorf("loki: %d %s for %d terms", len(s), what, n)
	}
	if len(s) == 0 {
		return nil, nil
	}
	return (*C.int64_t)(unsafe.Pointer(&s[0])), nil
}

// NewBool adds a Boolean variable and returns its positive literal.
func (m *Model) NewBool() (Lit, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	v, err := m.check(C.loki_new_bool(m.h))
	return Lit(v), err
}

// NewInt adds an integer variable that takes one value from lo to hi.
func (m *Model) NewInt(lo, hi int64) (IntVar, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	v, err := m.check(C.loki_new_int(m.h, C.int64_t(lo), C.int64_t(hi)))
	return IntVar(v), err
}

type litFunc func(*C.loki_model, *C.int32_t, C.int32_t) C.int32_t

func (m *Model) addLits(f litFunc, ls []Lit) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, n, err := lits(ls)
	if err != nil {
		return err
	}
	_, err = m.check(f(m.h, p, n))
	return err
}

// AddClause requires at least one of ls to be true.
func (m *Model) AddClause(ls ...Lit) error {
	return m.addLits(func(h *C.loki_model, p *C.int32_t, n C.int32_t) C.int32_t {
		return C.loki_add_clause(h, p, n)
	}, ls)
}

// AddAtMostOne allows at most one of ls to be true.
func (m *Model) AddAtMostOne(ls []Lit) error {
	return m.addLits(func(h *C.loki_model, p *C.int32_t, n C.int32_t) C.int32_t {
		return C.loki_add_at_most_one(h, p, n)
	}, ls)
}

// AddExactlyOne requires exactly one of ls to be true.
func (m *Model) AddExactlyOne(ls []Lit) error {
	return m.addLits(func(h *C.loki_model, p *C.int32_t, n C.int32_t) C.int32_t {
		return C.loki_add_exactly_one(h, p, n)
	}, ls)
}

// AddLinear requires the weights of the true ls to add up to (op) k. Nil
// weights mean 1 each.
func (m *Model) AddLinear(ls []Lit, weights []int64, op Op, k int64) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, n, err := lits(ls)
	if err != nil {
		return err
	}
	w, err := numbers(weights, n, "weights")
	if err != nil {
		return err
	}
	_, err = m.check(C.loki_add_linear(m.h, p, w, n, C.int32_t(op), C.int64_t(k)))
	return err
}

// AddIntLinear requires the sum of coefs[i] * xs[i] to be (op) k. Nil coefs
// mean 1 each.
func (m *Model) AddIntLinear(xs []IntVar, coefs []int64, op Op, k int64) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, n, err := vars(xs)
	if err != nil {
		return err
	}
	a, err := numbers(coefs, n, "coefs")
	if err != nil {
		return err
	}
	_, err = m.check(C.loki_add_int_linear(m.h, p, a, n, C.int32_t(op), C.int64_t(k)))
	return err
}

type extremeFunc func(*C.loki_model, C.int32_t, *C.int32_t, C.int32_t) C.int32_t

func (m *Model) addExtremeEquality(f extremeFunc, target IntVar, xs []IntVar) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, n, err := vars(xs)
	if err != nil {
		return err
	}
	_, err = m.check(f(m.h, C.int32_t(target), p, n))
	return err
}

// AddMaxEquality requires target to equal the largest of the nonempty xs.
func (m *Model) AddMaxEquality(target IntVar, xs []IntVar) error {
	return m.addExtremeEquality(func(h *C.loki_model, y C.int32_t, p *C.int32_t, n C.int32_t) C.int32_t {
		return C.loki_add_max_equality(h, y, p, n)
	}, target, xs)
}

// AddMinEquality requires target to equal the smallest of the nonempty xs.
func (m *Model) AddMinEquality(target IntVar, xs []IntVar) error {
	return m.addExtremeEquality(func(h *C.loki_model, y C.int32_t, p *C.int32_t, n C.int32_t) C.int32_t {
		return C.loki_add_min_equality(h, y, p, n)
	}, target, xs)
}

// AddAllDifferent requires pairwise distinct values. Use small finite
// domains, as the encoding enumerates every value.
func (m *Model) AddAllDifferent(xs []IntVar) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, n, err := vars(xs)
	if err != nil {
		return err
	}
	_, err = m.check(C.loki_add_all_different(m.h, p, n))
	return err
}

// Transition consumes Value and moves from state From to state To.
type Transition struct {
	From  int32
	Value int64
	To    int32
}

// AddAutomaton requires a path from start to an accepting state consuming
// xs in order. States range from zero through stateCount-1. For empty xs,
// start must be accepting. Multiple paths may consume the same sequence.
func (m *Model) AddAutomaton(xs []IntVar, stateCount, start int32, accepting []int32, transitions []Transition) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, n, err := vars(xs)
	if err != nil {
		return err
	}
	if len(accepting) > math.MaxInt32 || len(transitions) > math.MaxInt32 {
		return errors.New("loki: automaton array length exceeds int32")
	}
	edges := make([]C.loki_transition, len(transitions))
	for i, e := range transitions {
		edges[i] = C.loki_transition{from: C.int32_t(e.From), value: C.int64_t(e.Value), to: C.int32_t(e.To)}
	}
	finals := (*C.int32_t)(unsafe.Pointer(unsafe.SliceData(accepting)))
	_, err = m.check(C.loki_add_automaton(m.h, p, n, C.int32_t(stateCount), C.int32_t(start),
		finals, C.int32_t(len(accepting)), unsafe.SliceData(edges), C.int32_t(len(edges))))
	return err
}

// AddAbsEquality requires target to equal the absolute value of x.
func (m *Model) AddAbsEquality(target, x IntVar) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	_, err := m.check(C.loki_add_abs_equality(m.h, C.int32_t(target), C.int32_t(x)))
	return err
}

// AddMixedLinear compares the weights of the true ls plus the sum of
// coefs[i] * xs[i] with k using op. Nil weights or coefs mean 1 each.
func (m *Model) AddMixedLinear(ls []Lit, weights []int64, xs []IntVar, coefs []int64, op Op, k int64) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	p, nl, err := lits(ls)
	if err != nil {
		return err
	}
	w, err := numbers(weights, nl, "weights")
	if err != nil {
		return err
	}
	q, nx, err := vars(xs)
	if err != nil {
		return err
	}
	a, err := numbers(coefs, nx, "coefs")
	if err != nil {
		return err
	}
	_, err = m.check(C.loki_add_mixed_linear(m.h, p, w, nl, q, a, nx, C.int32_t(op), C.int64_t(k)))
	return err
}

type boundFunc func(*C.loki_model, C.int32_t, C.int64_t, *C.int32_t) C.int32_t

func (m *Model) intLit(f boundFunc, x IntVar, v int64) (Lit, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var lit C.int32_t
	if _, err := m.check(f(m.h, C.int32_t(x), C.int64_t(v), &lit)); err != nil {
		return 0, err
	}
	return Lit(lit), nil
}

// IntGe returns the literal [x >= v].
func (m *Model) IntGe(x IntVar, v int64) (Lit, error) {
	return m.intLit(func(h *C.loki_model, x C.int32_t, v C.int64_t, l *C.int32_t) C.int32_t {
		return C.loki_int_ge(h, x, v, l)
	}, x, v)
}

// IntLe returns the literal [x <= v].
func (m *Model) IntLe(x IntVar, v int64) (Lit, error) {
	return m.intLit(func(h *C.loki_model, x C.int32_t, v C.int64_t, l *C.int32_t) C.int32_t {
		return C.loki_int_le(h, x, v, l)
	}, x, v)
}

// IntEq returns a literal that is true exactly when x == v.
func (m *Model) IntEq(x IntVar, v int64) (Lit, error) {
	return m.intLit(func(h *C.loki_model, x C.int32_t, v C.int64_t, l *C.int32_t) C.int32_t {
		return C.loki_int_eq(h, x, v, l)
	}, x, v)
}

// Profile is a set of optimization settings for Options.
type Profile int32

const (
	// ProfileDefault is the usual search.
	ProfileDefault Profile = C.LOKI_PROFILE_DEFAULT
	// ProfileCoverage turns on presolve, level-2 linearization, a full root
	// LP, LP-guided decisions and exact repair of one-slot gaps: the CLI's
	// --opt-profile coverage.
	ProfileCoverage Profile = C.LOKI_PROFILE_COVERAGE
	// ProfileFullRoot enables presolve and a full root LP.
	ProfileFullRoot Profile = C.LOKI_PROFILE_FULL_ROOT
	// ProfileAdaptive uses short adaptive neighborhoods on the last priority.
	// One goal uses selective initial search. Ranked goals use presolve,
	// a full root LP and relaxation guidance. Explicit initial modes override
	// the initial guidance.
	ProfileAdaptive Profile = C.LOKI_PROFILE_ADAPTIVE
	// ProfileBounds adds stronger LP bounds for weighted Boolean and ranked goals.
	ProfileBounds Profile = C.LOKI_PROFILE_BOUNDS
	// ProfilePartition adds a first-priority probe for disjoint choices in ranked goals.
	ProfilePartition Profile = C.LOKI_PROFILE_PARTITION
	// ProfileBranch adds LP branching on a final weighted Boolean goal.
	ProfileBranch Profile = C.LOKI_PROFILE_BRANCH
	// ProfileBinaryTree uses integer slack branching on small Boolean models.
	ProfileBinaryTree Profile = C.LOKI_PROFILE_BINARY_TREE
	// ProfileBinaryAuto selects dynamic programming, capacity bounds,
	// SAT search or LP branching based on the constraints.
	// Both binary profiles use ordinary search for unsupported models and limits.
	ProfileBinaryAuto Profile = C.LOKI_PROFILE_BINARY_AUTO
)

// InitialSearch guides optimization of the first goal. The profile's
// settings still apply, including persistent LP guidance in ProfileCoverage.
type InitialSearch int32

const (
	InitialDefault      InitialSearch = C.LOKI_INITIAL_DEFAULT
	InitialCoefficients InitialSearch = C.LOKI_INITIAL_COEFFICIENTS // objective phases and Boolean priority
	InitialRelaxation   InitialSearch = C.LOKI_INITIAL_RELAXATION   // LP phases through the first solution
	InitialSelective    InitialSearch = C.LOKI_INITIAL_SELECTIVE    // conditional LP phases
)

// Options are limits and settings for one solve. The zero value means no
// limits and the default profile. The limits count the whole call.
type Options struct {
	TimeLimit     time.Duration // wall clock; 0 for none
	MaxWork       float64       // deterministic seconds, the same on every run; 0 for none
	MaxConflicts  int64         // 0 for none
	Seed          uint64        // large neighbourhood search seed (optimization only)
	Profile       Profile       // optimization only
	InitialSearch InitialSearch // optimization only

	// PrioritizeHints tries Boolean variables in AddHint order after
	// propagation and assumptions, until the first conflict or solution.
	// Repeated satisfaction calls on an unchanged model keep saved phases.
	// Suggestions are reversible. This does not prioritize AddIntHint.
	PrioritizeHints bool
}

// run calls f with opts in C form, and stops it when ctx is done: a goroutine
// waits for ctx and sets a C stop flag. If ctx is done before the call, it
// returns Unknown and ctx's error without calling f.
func (m *Model) run(ctx context.Context, opts *Options, f func(*C.loki_options) C.int32_t) (Result, error) {
	if m.h == nil {
		return Unknown, ErrClosed
	}
	if err := ctx.Err(); err != nil {
		return Unknown, err
	}
	defer runtime.KeepAlive(m)

	o := C.loki_options{size: C.sizeof_loki_options}
	if opts != nil {
		o.time_limit = C.double(opts.TimeLimit.Seconds())
		o.max_work = C.double(opts.MaxWork)
		o.max_conflicts = C.int64_t(opts.MaxConflicts)
		o.seed = C.uint64_t(opts.Seed)
		o.profile = C.int32_t(opts.Profile)
		o.initial_search = C.int32_t(opts.InitialSearch)
		if opts.PrioritizeHints {
			o.prioritize_hints = 1
		}
	}
	if ctx.Done() != nil {
		stop := C.loki_stop_new()
		if stop == nil {
			panic("loki: out of memory")
		}
		o.stop = stop
		// The defers run last first: the watcher is told to finish, it
		// finishes, and only then is the flag it may set freed.
		defer C.loki_stop_free(stop)
		var watcher sync.WaitGroup
		defer watcher.Wait()
		done := make(chan struct{})
		defer close(done)
		watcher.Go(func() {
			select {
			case <-ctx.Done():
				C.loki_stop_request(stop)
			case <-done:
			}
		})
	}
	r, err := m.check(f(&o))
	return Result(r), err
}

// Solve solves the model. After Sat, Value and IntValue read the solution.
func (m *Model) Solve() (Result, error) {
	return m.SolveContext(context.Background(), nil)
}

// SolveContext solves the model within the limits of opts (nil for none;
// optimization settings have no effect). A limit, or ctx being done, ends it with
// Unknown and a nil error; if ctx is done before it starts, it returns ctx's
// error. After Sat, Value and IntValue read the solution.
func (m *Model) SolveContext(ctx context.Context, opts *Options) (Result, error) {
	return m.run(ctx, opts, func(o *C.loki_options) C.int32_t {
		return C.loki_solve_opts(m.h, o)
	})
}

type optimizeFunc func(*C.loki_model, *C.int32_t, *C.int64_t, C.int32_t, *C.int32_t, *C.int64_t, C.int32_t, *C.loki_options) C.int32_t

func (m *Model) optimize(ctx context.Context, f optimizeFunc, g Goal, opts *Options) (Result, error) {
	if m.h == nil {
		return Unknown, ErrClosed
	}
	lp, ln, err := lits(g.Lits)
	if err != nil {
		return Unknown, err
	}
	w, err := numbers(g.Weights, ln, "weights")
	if err != nil {
		return Unknown, err
	}
	vp, vn, err := vars(g.Vars)
	if err != nil {
		return Unknown, err
	}
	a, err := numbers(g.Coefs, vn, "coefs")
	if err != nil {
		return Unknown, err
	}
	// The slices stay reachable through g until run returns.
	defer runtime.KeepAlive(g)
	return m.run(ctx, opts, func(o *C.loki_options) C.int32_t {
		return f(m.h, lp, w, ln, vp, a, vn, o)
	})
}

// Minimize solves for the smallest value of g. After Sat, ObjectiveValue
// reads it. Each call adds one integer variable and one constraint.
func (m *Model) Minimize(g Goal) (Result, error) {
	return m.MinimizeContext(context.Background(), g, nil)
}

// Maximize solves for the largest value of g. See Minimize.
func (m *Model) Maximize(g Goal) (Result, error) {
	return m.MaximizeContext(context.Background(), g, nil)
}

// MinimizeContext is Minimize within the limits and settings of opts (nil
// for none). A limit, or ctx being done, ends it with Sat and the best
// solution so far (Optimal reports false), or Unknown if none was found, and
// a nil error; if ctx is done before it starts, it returns ctx's error.
func (m *Model) MinimizeContext(ctx context.Context, g Goal, opts *Options) (Result, error) {
	return m.optimize(ctx, func(h *C.loki_model, lp *C.int32_t, w *C.int64_t, ln C.int32_t, vp *C.int32_t, a *C.int64_t, vn C.int32_t, o *C.loki_options) C.int32_t {
		return C.loki_minimize_opts(h, lp, w, ln, vp, a, vn, o)
	}, g, opts)
}

// MaximizeContext is Maximize with a context and options. See
// MinimizeContext.
func (m *Model) MaximizeContext(ctx context.Context, g Goal, opts *Options) (Result, error) {
	return m.optimize(ctx, func(h *C.loki_model, lp *C.int32_t, w *C.int64_t, ln C.int32_t, vp *C.int32_t, a *C.int64_t, vn C.int32_t, o *C.loki_options) C.int32_t {
		return C.loki_maximize_opts(h, lp, w, ln, vp, a, vn, o)
	}, g, opts)
}

// Optimal reports whether the last solution's objective is proven the best:
// false if a limit or ctx stopped Minimize or Maximize first.
func (m *Model) Optimal() (bool, error) {
	if m.h == nil {
		return false, ErrClosed
	}
	defer runtime.KeepAlive(m)
	v, err := m.check(C.loki_optimal(m.h))
	return v == 1, err
}

// ObjectiveBound returns the best objective any solution could have: when
// minimizing none costs less, when maximizing none is worth more. It equals
// ObjectiveValue once that is optimal, and is there after Minimize or
// Maximize says Sat or Unknown.
func (m *Model) ObjectiveBound() (int64, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var v C.int64_t
	if _, err := m.check(C.loki_objective_bound(m.h, &v)); err != nil {
		return 0, err
	}
	return int64(v), nil
}

// FinalBound returns a lower bound on the last cost of a multi-goal solve
// once the preceding goals have all been proved optimal.
func (m *Model) FinalBound() (int64, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var v C.int64_t
	if _, err := m.check(C.loki_final_bound(m.h, &v)); err != nil {
		return 0, err
	}
	return int64(v), nil
}

// SearchStats describes the last optimization. If Solutions is zero, the
// first-solution fields are zero. Work is measured in deterministic seconds.
type SearchStats struct {
	FirstSolutionTime time.Duration
	FirstSolutionWork float64
	DeterministicTime float64
	FirstObjective    int64 // first solution's value for goal 0, in the caller's direction
	Solutions         int64
	ProvenGoals       int64 // number of consecutive proven goals starting at goal 0
	Conflicts         int64
	Decisions         int64
	Propagations      int64 // main solver only, as are Restarts and LPPhaseChoices
	Restarts          int64
	LPPhaseChoices    int64
	LNSTries          int64
	LNSImprovements   int64
}

// SearchStats returns a snapshot after optimization, including Unsat and
// Unknown. A plain solve or a model change that drops results clears it.
func (m *Model) SearchStats() (SearchStats, error) {
	if m.h == nil {
		return SearchStats{}, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var s C.loki_search_stats
	if _, err := m.check(C.loki_get_search_stats(m.h, &s, C.sizeof_loki_search_stats)); err != nil {
		return SearchStats{}, err
	}
	return SearchStats{
		FirstSolutionTime: time.Duration(math.Round(float64(s.first_solution_time) * float64(time.Second))),
		FirstSolutionWork: float64(s.first_solution_work),
		DeterministicTime: float64(s.deterministic_time),
		FirstObjective:    int64(s.first_objective),
		Solutions:         int64(s.solutions),
		ProvenGoals:       int64(s.proven_goals),
		Conflicts:         int64(s.conflicts),
		Decisions:         int64(s.decisions),
		Propagations:      int64(s.propagations),
		Restarts:          int64(s.restarts),
		LPPhaseChoices:    int64(s.lp_phase_choices),
		LNSTries:          int64(s.lns_tries),
		LNSImprovements:   int64(s.lns_improvements),
	}, nil
}

// FirstSolutionTime returns how long the last Minimize, Maximize or
// MinimizeLex took to find its first solution, counted from when the solver
// started on it (presolve included, checking the goals not). It is there
// after one said Sat.
func (m *Model) FirstSolutionTime() (time.Duration, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var s C.double
	if _, err := m.check(C.loki_first_solution_time(m.h, &s)); err != nil {
		return 0, err
	}
	return time.Duration(math.Round(float64(s) * float64(time.Second))), nil
}

// SolutionCount returns how many solutions the last Minimize, Maximize or
// MinimizeLex found, each better than the one before: at least 1. It is
// there after one said Sat.
func (m *Model) SolutionCount() (int64, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var n C.int64_t
	if _, err := m.check(C.loki_solution_count(m.h, &n)); err != nil {
		return 0, err
	}
	return int64(n), nil
}

// SolveAssuming is SolveContext with the assumptions held true for this solve
// only. The model keeps its solver from one solve to the next while it is
// unchanged (hints included), so what it learned carries over: many
// assumptions can be tried cheaply. After Unsat, Failed and BrokenRules say
// what to blame.
func (m *Model) SolveAssuming(ctx context.Context, assumptions []Lit, opts *Options) (Result, error) {
	if m.h == nil {
		return Unknown, ErrClosed
	}
	p, n, err := lits(assumptions)
	if err != nil {
		return Unknown, err
	}
	defer runtime.KeepAlive(assumptions)
	return m.run(ctx, opts, func(o *C.loki_options) C.int32_t {
		return C.loki_solve_assuming(m.h, p, n, o)
	})
}

// Failed reports whether the last solve, which was Unsat, blames assumption
// l. A rule's label counts as an assumption.
func (m *Model) Failed(l Lit) (bool, error) {
	if m.h == nil {
		return false, ErrClosed
	}
	defer runtime.KeepAlive(m)
	v, err := m.check(C.loki_failed(m.h, C.int32_t(l)))
	return v == 1, err
}

// BeginRule starts a rule called name and returns its label: every clause
// and sum added until EndRule belongs to the rule, and holds only while the
// label is true. Every solve holds every rule; when one is Unsat, BrokenRules
// names the rules that clash. Rules don't nest.
func (m *Model) BeginRule(name string) (Lit, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	cs := C.CString(name)
	defer C.free(unsafe.Pointer(cs))
	v, err := m.check(C.loki_begin_rule(m.h, cs))
	return Lit(v), err
}

// EndRule ends the rule BeginRule started.
func (m *Model) EndRule() error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	_, err := m.check(C.loki_end_rule(m.h))
	return err
}

// Rule calls add between BeginRule(name) and EndRule, and returns the rule's
// label: the constraints add makes belong to the rule. The rule ends even if
// add fails.
func (m *Model) Rule(name string, add func() error) (Lit, error) {
	label, err := m.BeginRule(name)
	if err != nil {
		return 0, err
	}
	addErr := add()
	if err := m.EndRule(); err != nil {
		return 0, err
	}
	return label, addErr
}

// BrokenRules returns the names of the rules the last solve, which was Unsat,
// blames. None means the model is Unsat without them (or only assumptions are
// to blame).
func (m *Model) BrokenRules() ([]string, error) {
	if m.h == nil {
		return nil, ErrClosed
	}
	defer runtime.KeepAlive(m)
	n, err := m.check(C.loki_broken_rules(m.h))
	if err != nil {
		return nil, err
	}
	names := make([]string, n)
	for i := range names {
		cs := C.loki_broken_rule(m.h, C.int32_t(i))
		if cs == nil {
			_, err := m.check(C.LOKI_ERR_ARGUMENT)
			return nil, err
		}
		names[i] = C.GoString(cs)
	}
	return names, nil
}

// AddHint suggests making l true. Set Options.PrioritizeHints to also try
// the hinted variables first. Use a constraint or assumption for a required choice.
func (m *Model) AddHint(l Lit) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	_, err := m.check(C.loki_add_hint(m.h, C.int32_t(l)))
	return err
}

// AddIntHint suggests value for x. See AddHint.
func (m *Model) AddIntHint(x IntVar, value int64) error {
	if m.h == nil {
		return ErrClosed
	}
	defer runtime.KeepAlive(m)
	_, err := m.check(C.loki_add_int_hint(m.h, C.int32_t(x), C.int64_t(value)))
	return err
}

// MinimizeLex minimizes goals in priority order: goals[0] first, then
// goals[1] among the solutions where goals[0] is at its best, and so on. To
// maximize a goal, negate its weights and coefs. GoalValue reads each goal's
// value; ObjectiveValue and ObjectiveBound are about goals[0], Optimal about
// all of them. Limits and ctx as for MinimizeContext. Each call adds one
// integer variable and one constraint per goal.
func (m *Model) MinimizeLex(ctx context.Context, goals []Goal, opts *Options) (Result, error) {
	if m.h == nil {
		return Unknown, ErrClosed
	}
	if len(goals) > 1<<31-1 {
		return Unknown, fmt.Errorf("loki: %d goals don't fit in an int32", len(goals))
	}
	// The C goals hold pointers to the Go slices, so they live in C memory:
	// cgo doesn't allow Go memory that holds Go pointers to be passed to C.
	var cg *C.loki_goal
	if len(goals) > 0 {
		cg = (*C.loki_goal)(C.calloc(C.size_t(len(goals)), C.sizeof_loki_goal))
		if cg == nil {
			panic("loki: out of memory")
		}
		defer C.free(unsafe.Pointer(cg))
	}
	cs := unsafe.Slice(cg, len(goals))
	pinner := runtime.Pinner{}
	defer pinner.Unpin()
	for i, g := range goals {
		lp, ln, err := lits(g.Lits)
		if err != nil {
			return Unknown, err
		}
		w, err := numbers(g.Weights, ln, "weights")
		if err != nil {
			return Unknown, err
		}
		vp, vn, err := vars(g.Vars)
		if err != nil {
			return Unknown, err
		}
		a, err := numbers(g.Coefs, vn, "coefs")
		if err != nil {
			return Unknown, err
		}
		for _, p := range []unsafe.Pointer{unsafe.Pointer(lp), unsafe.Pointer(w), unsafe.Pointer(vp), unsafe.Pointer(a)} {
			if p != nil {
				pinner.Pin(p)
			}
		}
		cs[i] = C.loki_goal{lits: lp, weights: w, vars: vp, coefs: a, n_lits: ln, n_vars: vn}
	}
	return m.run(ctx, opts, func(o *C.loki_options) C.int32_t {
		return C.loki_minimize_lex(m.h, cg, C.int32_t(len(goals)), o)
	})
}

// GoalValue returns goal k's value in the last solution: goal 0 is
// ObjectiveValue, and MinimizeLex has one per goal.
func (m *Model) GoalValue(k int) (int64, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	if k < 0 || k > 1<<31-1 {
		return 0, fmt.Errorf("loki: no goal %d", k)
	}
	defer runtime.KeepAlive(m)
	var v C.int64_t
	if _, err := m.check(C.loki_goal_value(m.h, C.int32_t(k), &v)); err != nil {
		return 0, err
	}
	return int64(v), nil
}

// Value reports whether l is true in the last solution.
func (m *Model) Value(l Lit) (bool, error) {
	if m.h == nil {
		return false, ErrClosed
	}
	defer runtime.KeepAlive(m)
	v, err := m.check(C.loki_value(m.h, C.int32_t(l)))
	return v == 1, err
}

// IntValue returns x's value in the last solution.
func (m *Model) IntValue(x IntVar) (int64, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var v C.int64_t
	if _, err := m.check(C.loki_int_value(m.h, C.int32_t(x), &v)); err != nil {
		return 0, err
	}
	return int64(v), nil
}

// ObjectiveValue returns the objective of the last solution from Minimize or
// Maximize.
func (m *Model) ObjectiveValue() (int64, error) {
	if m.h == nil {
		return 0, ErrClosed
	}
	defer runtime.KeepAlive(m)
	var v C.int64_t
	if _, err := m.check(C.loki_objective_value(m.h, &v)); err != nil {
		return 0, err
	}
	return int64(v), nil
}
