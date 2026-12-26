package loki

import (
	"context"
	"errors"
	"math"
	"testing"
	"time"
)

// pigeons puts n+1 pigeons into n holes, at most one per hole (pairwise
// clauses, which no LP or clique sees). Without escape it is the pigeonhole
// problem: Unsat, and far too hard to prove for n = 12. With escape, each
// pigeon may be let off instead, and the returned "let off" literals are the
// objective: the optimum is 1, and proving it is just as hard.
func pigeons(t *testing.T, m *Model, n int, escape bool) []Lit {
	t.Helper()
	in := make([][]Lit, n+1)
	var off []Lit
	for p := range in {
		for range n {
			in[p] = append(in[p], must(m.NewBool()))
		}
		some := append([]Lit(nil), in[p]...)
		if escape {
			x := must(m.NewBool())
			off = append(off, x)
			some = append(some, x)
		}
		noErr(t, m.AddClause(some...))
	}
	for h := range n {
		for p := range in {
			for q := p + 1; q < len(in); q++ {
				noErr(t, m.AddClause(-in[p][h], -in[q][h]))
			}
		}
	}
	return off
}

func TestOptionsAreChecked(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a := must(m.NewBool())
	ctx := context.Background()
	for _, o := range []Options{
		{TimeLimit: -time.Second},
		{MaxWork: -1},
		{MaxWork: math.NaN()},
		{MaxConflicts: -1},
		{Profile: 9},
		{InitialSearch: -1},
		{InitialSearch: 4},
	} {
		_, err := m.SolveContext(ctx, &o)
		var e *Error
		if !errors.As(err, &e) || e.Code != -7 {
			t.Errorf("SolveContext(%+v): got %v, want LOKI_ERR_ARGUMENT", o, err)
		}
		if _, err := m.MinimizeContext(ctx, Goal{Lits: []Lit{a}}, &o); err == nil {
			t.Errorf("MinimizeContext(%+v) accepted it", o)
		}
	}
}

func TestOptimalAndBound(t *testing.T) {
	m := NewModel()
	defer m.Close()
	if _, err := m.Optimal(); err == nil {
		t.Fatal("Optimal before any optimization: want an error")
	}
	x, y := must(m.NewInt(0, 5)), must(m.NewInt(0, 5))
	noErr(t, m.AddIntLinear([]IntVar{x, y}, nil, Ge, 4))
	g := Goal{Vars: []IntVar{x, y}, Coefs: []int64{3, 2}}
	for _, p := range []Profile{ProfileDefault, ProfileCoverage, ProfileFullRoot, ProfileAdaptive, ProfileBounds} {
		r := must(m.MinimizeContext(context.Background(), g, &Options{Profile: p, Seed: 3}))
		if r != Sat || must(m.ObjectiveValue()) != 8 || !must(m.Optimal()) || must(m.ObjectiveBound()) != 8 {
			t.Fatalf("profile %d: got %v, cost %d, bound %d; want Sat, proven 8", p, r,
				must(m.ObjectiveValue()), must(m.ObjectiveBound()))
		}
	}
	if r := must(m.Maximize(g)); r != Sat || must(m.ObjectiveBound()) != 25 {
		t.Fatalf("maximize: %v, bound %d; want Sat, 25", r, must(m.ObjectiveBound()))
	}
}

func TestFirstSolutionTimeAndCount(t *testing.T) {
	m := NewModel()
	defer m.Close()
	if _, err := m.FirstSolutionTime(); err == nil {
		t.Fatal("FirstSolutionTime before any optimization: want an error")
	}
	if _, err := m.SolutionCount(); err == nil {
		t.Fatal("SolutionCount before any optimization: want an error")
	}
	off := pigeons(t, m, 5, true)
	start := time.Now()
	if r := must(m.Minimize(Goal{Lits: off})); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	elapsed := time.Since(start)
	if d := must(m.FirstSolutionTime()); d <= 0 || d > elapsed {
		t.Fatalf("first solution after %v, the call took %v", d, elapsed)
	}
	if n := must(m.SolutionCount()); n < 1 {
		t.Fatalf("%d solutions, want at least 1", n)
	}

	// A change to the model drops both.
	must(m.NewBool())
	if _, err := m.FirstSolutionTime(); err == nil {
		t.Fatal("FirstSolutionTime after a change: want an error")
	}
	if _, err := m.SolutionCount(); err == nil {
		t.Fatal("SolutionCount after a change: want an error")
	}
	m.Close()
	if _, err := m.FirstSolutionTime(); err != ErrClosed {
		t.Fatalf("FirstSolutionTime after Close: got %v, want ErrClosed", err)
	}
	if _, err := m.SolutionCount(); err != ErrClosed {
		t.Fatalf("SolutionCount after Close: got %v, want ErrClosed", err)
	}
}

func TestLimitsStopASolve(t *testing.T) {
	m := NewModel()
	defer m.Close()
	pigeons(t, m, 12, false)
	ctx := context.Background()
	for _, o := range []Options{{MaxConflicts: 200}, {MaxWork: 0.01}, {TimeLimit: 50 * time.Millisecond}} {
		if r := must(m.SolveContext(ctx, &o)); r != Unknown {
			t.Errorf("%+v: got %v, want Unknown", o, r)
		}
	}
}

// The context stops a solve that has no limits of its own, soon after it is
// done.
func TestContextStopsASolve(t *testing.T) {
	m := NewModel()
	defer m.Close()
	off := pigeons(t, m, 12, true)

	ctx, cancel := context.WithTimeout(context.Background(), 100*time.Millisecond)
	defer cancel()
	start := time.Now()
	r := must(m.MinimizeContext(ctx, Goal{Lits: off}, nil))
	if took := time.Since(start); took > 5*time.Second {
		t.Fatalf("took %v to stop", took)
	}
	if r != Sat {
		t.Fatalf("got %v, want Sat with the best solution so far", r)
	}
	cost, bound := must(m.ObjectiveValue()), must(m.ObjectiveBound())
	if must(m.Optimal()) || cost < 1 || bound >= cost {
		t.Fatalf("optimal %v, cost %d, bound %d; want not optimal, bound < cost, cost >= 1",
			must(m.Optimal()), cost, bound)
	}

	// The model is fine afterwards: with no pigeon let off, it is the
	// pigeonhole problem, which a conflict limit stops.
	for _, l := range off {
		noErr(t, m.AddClause(-l))
	}
	r, err := m.SolveContext(context.Background(), &Options{MaxConflicts: 100})
	noErr(t, err)
	if r != Unknown {
		t.Fatalf("pigeonhole with a conflict limit: got %v, want Unknown", r)
	}

	// Cancelled from another goroutine, the plain way.
	ctx, cancel = context.WithCancel(context.Background())
	time.AfterFunc(50*time.Millisecond, cancel)
	if r := must(m.SolveContext(ctx, nil)); r != Unknown {
		t.Fatalf("cancelled: got %v, want Unknown", r)
	}
}

func TestDoneContextSkipsTheSolve(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a := must(m.NewBool())
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if r, err := m.SolveContext(ctx, nil); r != Unknown || !errors.Is(err, context.Canceled) {
		t.Fatalf("got %v, %v; want Unknown, context.Canceled", r, err)
	}
	if r, err := m.MinimizeContext(ctx, Goal{Lits: []Lit{a}}, nil); r != Unknown || !errors.Is(err, context.Canceled) {
		t.Fatalf("got %v, %v; want Unknown, context.Canceled", r, err)
	}
	// A context that finishes right after a solve doesn't touch the next one.
	ctx, cancel = context.WithCancel(context.Background())
	if r := must(m.SolveContext(ctx, nil)); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	cancel()
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
}

func TestInitialSearch(t *testing.T) {
	for _, mode := range []InitialSearch{InitialDefault, InitialCoefficients, InitialRelaxation, InitialSelective} {
		m := NewModel()
		defer m.Close()
		a, b := must(m.NewBool()), must(m.NewBool())
		noErr(t, m.AddExactlyOne([]Lit{a, b}))
		g := Goal{Lits: []Lit{b}, Weights: []int64{7}}
		r := must(m.MaximizeContext(context.Background(), g, &Options{InitialSearch: mode}))
		if r != Sat || must(m.ObjectiveValue()) != 7 || !must(m.Optimal()) {
			t.Fatalf("mode %d: expected proven 7", mode)
		}
		stats := must(m.SearchStats())
		want := int64(7)
		if mode == InitialDefault {
			want = 0
		}
		if stats.FirstObjective != want || stats.ProvenGoals != 1 ||
			stats.Solutions != must(m.SolutionCount()) || stats.FirstSolutionTime != must(m.FirstSolutionTime()) ||
			stats.FirstSolutionWork <= 0 || stats.FirstSolutionWork > stats.DeterministicTime ||
			(stats.LPPhaseChoices > 0) != (mode == InitialRelaxation || mode == InitialSelective) {
			t.Fatalf("mode %d: unexpected stats %+v", mode, stats)
		}
	}
}

func TestBoundsProfile(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b, c := must(m.NewBool()), must(m.NewBool()), must(m.NewBool())
	noErr(t, m.AddClause(a, -b, c))
	g := Goal{Lits: []Lit{a, -b, c}, Weights: []int64{-5, -3, -4}}
	opts := Options{Profile: ProfileBounds}
	if must(m.MaximizeContext(context.Background(), g, &opts)) != Sat ||
		must(m.ObjectiveValue()) != -3 || must(m.ObjectiveBound()) != -3 || !must(m.Optimal()) {
		t.Fatal("expected certified maximum of -3")
	}
}

func TestPartitionProfile(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b, c, d := must(m.NewBool()), must(m.NewBool()), must(m.NewBool()), must(m.NewBool())
	noErr(t, m.AddLinear([]Lit{a, b}, nil, Le, 1))
	noErr(t, m.AddLinear([]Lit{c, d}, nil, Le, 1))
	goals := []Goal{{Lits: []Lit{-a, -b, -c, -d}}, {Lits: []Lit{b, d}}}
	opts := Options{Profile: ProfilePartition}
	if must(m.MinimizeLex(context.Background(), goals, &opts)) != Sat ||
		must(m.GoalValue(0)) != 2 || must(m.GoalValue(1)) != 0 || !must(m.Optimal()) {
		t.Fatal("expected two covered groups and zero secondary cost")
	}
}

func TestBranchProfile(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b, c := must(m.NewBool()), must(m.NewBool()), must(m.NewBool())
	noErr(t, m.AddExactlyOne([]Lit{a, b, c}))
	goals := []Goal{{Lits: []Lit{a}}, {Lits: []Lit{a, b, c}, Weights: []int64{-9, -2, -5}}}
	opts := Options{Profile: ProfileBranch}
	if must(m.MinimizeLex(context.Background(), goals, &opts)) != Sat || must(m.ObjectiveBound()) != 0 || must(m.FinalBound()) != -5 || !must(m.Optimal()) {
		t.Fatal("expected final bound conditional on the first goal")
	}
	must(m.NewBool())
	if _, err := m.FinalBound(); err == nil {
		t.Fatal("stale final bound")
	}
}

func TestAdaptiveProfile(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b := must(m.NewBool()), must(m.NewBool())
	noErr(t, m.AddExactlyOne([]Lit{a, b}))
	goals := []Goal{{Lits: []Lit{b}, Weights: []int64{-7}}, {Lits: []Lit{a}}}
	opts := Options{Profile: ProfileAdaptive, Seed: 1}
	ctx := context.Background()
	if must(m.MinimizeLex(ctx, goals, &opts)) != Sat || must(m.SearchStats()).ProvenGoals != 2 ||
		must(m.GoalValue(0)) != -7 || must(m.GoalValue(1)) != 0 {
		t.Fatal("expected proven adaptive optimum")
	}
	opts.MaxWork = 1e-12
	if must(m.MinimizeLex(ctx, goals, &opts)) != Unknown {
		t.Fatal("expected interruption before first solution")
	}
}

func TestStatsLifetime(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b := must(m.NewBool()), must(m.NewBool())
	if _, err := m.SearchStats(); err == nil {
		t.Fatal("stats before optimization")
	}
	goals := []Goal{{Lits: []Lit{a}}, {Lits: []Lit{-b}}}
	opts := Options{InitialSearch: InitialRelaxation, Profile: ProfileFullRoot}
	ctx := context.Background()
	if must(m.MinimizeLex(ctx, goals, &opts)) != Sat || must(m.SearchStats()).ProvenGoals != 2 {
		t.Fatal("expected two proven priorities")
	}
	opts.MaxWork = 1e-12
	if must(m.MinimizeContext(ctx, goals[0], &opts)) != Unknown {
		t.Fatal("expected work limit before first solution")
	}
	stats := must(m.SearchStats())
	if stats.Solutions != 0 || stats.ProvenGoals != 0 || stats.FirstSolutionWork != 0 || stats.FirstSolutionTime != 0 {
		t.Fatalf("stale report after interruption: %+v", stats)
	}
	must(m.NewBool())
	if _, err := m.SearchStats(); err == nil {
		t.Fatal("stale stats after a model change")
	}
	m.Close()
	if _, err := m.SearchStats(); err != ErrClosed {
		t.Fatalf("after Close: %v", err)
	}
}

func TestPrioritizeHintsRetry(t *testing.T) {
	ctx := context.Background()
	for _, enabled := range []bool{false, true} {
		m := NewModel()
		defer m.Close()
		// Two shifts with a previous assignment for each. A manual edit
		// overrides the first hint and leaves the second shift free.
		a, b := must(m.NewBool()), must(m.NewBool())
		c, d := must(m.NewBool()), must(m.NewBool())
		noErr(t, m.AddExactlyOne([]Lit{a, b}))
		noErr(t, m.AddExactlyOne([]Lit{c, d}))
		noErr(t, m.AddHint(b))
		noErr(t, m.AddHint(d))
		opts := &Options{PrioritizeHints: enabled}
		if must(m.SolveAssuming(ctx, []Lit{a}, opts)) != Sat ||
			!must(m.Value(a)) || must(m.Value(b)) || must(m.Value(d)) != enabled {
			t.Fatalf("unexpected assignment with PrioritizeHints=%t", enabled)
		}
		if must(m.SolveAssuming(ctx, []Lit{b, c}, opts)) != Sat ||
			!must(m.Value(b)) || !must(m.Value(c)) {
			t.Fatal("retry failed to release the previous edit or override the hint")
		}
	}
}

func TestPrioritizeHintsOptimization(t *testing.T) {
	for _, enabled := range []bool{false, true} {
		m := NewModel()
		defer m.Close()
		a, b := must(m.NewBool()), must(m.NewBool())
		noErr(t, m.AddExactlyOne([]Lit{a, b}))
		noErr(t, m.AddHint(b))
		// The previous choice is feasible but loses to the new preference.
		g := Goal{Lits: []Lit{a}, Weights: []int64{7}}
		r := must(m.MaximizeContext(context.Background(), g, &Options{PrioritizeHints: enabled}))
		stats := must(m.SearchStats())
		want := int64(7)
		if enabled {
			want = 0
		}
		if r != Sat || stats.FirstObjective != want || !must(m.Optimal()) || must(m.ObjectiveValue()) != 7 {
			t.Fatalf("PrioritizeHints=%t: unexpected result %v, stats %+v", enabled, r, stats)
		}
	}
}

func TestBinaryAutoCapacities(t *testing.T) {
	m := NewModel()
	defer m.Close()
	x := make([]Lit, 6)
	for i := range x {
		x[i] = must(m.NewBool())
	}
	noErr(t, m.AddExactlyOne(x[:3]))
	noErr(t, m.AddExactlyOne(x[3:]))
	for i, load := range []int64{3, 4, 5} {
		noErr(t, m.AddLinear([]Lit{x[i], x[3+i]}, []int64{load, load}, Le, 5))
	}
	goal := Goal{Lits: x, Weights: []int64{7, 1, 2, 10, 3, 1}}
	opts := &Options{Profile: ProfileBinaryAuto}
	if must(m.MaximizeContext(context.Background(), goal, opts)) != Sat || !must(m.Optimal()) {
		t.Fatal("expected a proved optimal assignment")
	}
	if must(m.ObjectiveValue()) != 12 || must(m.FinalBound()) != 12 || !must(m.Value(x[2])) || !must(m.Value(x[3])) {
		t.Fatal("wrong choices or objective bound")
	}
}

func TestBinaryProfiles(t *testing.T) {
	for _, profile := range []Profile{ProfileBinaryAuto, ProfileBinaryTree} {
		m := NewModel()
		defer m.Close()
		a, b, c := must(m.NewBool()), must(m.NewBool()), must(m.NewBool())
		noErr(t, m.AddClause(a, b))
		noErr(t, m.AddClause(b, c))
		opts := &Options{Profile: profile}
		goal := Goal{Lits: []Lit{a, b, c}, Weights: []int64{3, 4, 2}}
		ctx := context.Background()
		if must(m.MinimizeContext(ctx, goal, opts)) != Sat || !must(m.Optimal()) || must(m.ObjectiveBound()) != 4 || !must(m.Value(b)) {
			t.Fatal("wrong minimum")
		}
		noErr(t, m.AddHint(b))
		goal.Lits = []Lit{-a, b, -c}
		if must(m.MaximizeContext(ctx, goal, opts)) != Sat || must(m.ObjectiveValue()) != 9 || must(m.FinalBound()) != 9 {
			t.Fatal("wrong maximum")
		}
		stats := must(m.SearchStats())
		if stats.FirstObjective != 9 || stats.ProvenGoals != 1 || stats.Solutions != 1 {
			t.Fatalf("wrong search stats %+v", stats)
		}
		opts.MaxWork = 1e-12
		if must(m.MinimizeContext(ctx, goal, opts)) != Unknown {
			t.Fatal("ignored work limit")
		}
	}
}
