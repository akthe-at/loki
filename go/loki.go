// Package loki is a Go binding to loki, a constraint solver written in Odin.
// It calls loki's C API (include/loki.h) through cgo, linked statically from
// build/libloki.a (scripts/test_go.sh builds it).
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
#cgo CFLAGS: -I${SRCDIR}/../include
#cgo amd64 LDFLAGS: ${SRCDIR}/../build/libloki.a
#cgo arm64 LDFLAGS: ${SRCDIR}/../build/arm64/libloki.a
#include "loki.h"
*/
import "C"

import (
	"errors"
	"fmt"
	"runtime"
	"sync/atomic"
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

// Solve solves the model. After Sat, Value and IntValue read the solution.
func (m *Model) Solve() (Result, error) {
	if m.h == nil {
		return Unknown, ErrClosed
	}
	defer runtime.KeepAlive(m)
	r, err := m.check(C.loki_solve(m.h))
	return Result(r), err
}

type optimizeFunc func(*C.loki_model, *C.int32_t, *C.int64_t, C.int32_t, *C.int32_t, *C.int64_t, C.int32_t) C.int32_t

func (m *Model) optimize(f optimizeFunc, g Goal) (Result, error) {
	if m.h == nil {
		return Unknown, ErrClosed
	}
	defer runtime.KeepAlive(m)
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
	r, err := m.check(f(m.h, lp, w, ln, vp, a, vn))
	return Result(r), err
}

// Minimize solves for the smallest value of g. After Sat, ObjectiveValue
// reads it. Each call adds one integer variable and one constraint.
func (m *Model) Minimize(g Goal) (Result, error) {
	return m.optimize(func(h *C.loki_model, lp *C.int32_t, w *C.int64_t, ln C.int32_t, vp *C.int32_t, a *C.int64_t, vn C.int32_t) C.int32_t {
		return C.loki_minimize(h, lp, w, ln, vp, a, vn)
	}, g)
}

// Maximize solves for the largest value of g. See Minimize.
func (m *Model) Maximize(g Goal) (Result, error) {
	return m.optimize(func(h *C.loki_model, lp *C.int32_t, w *C.int64_t, ln C.int32_t, vp *C.int32_t, a *C.int64_t, vn C.int32_t) C.int32_t {
		return C.loki_maximize(h, lp, w, ln, vp, a, vn)
	}, g)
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
