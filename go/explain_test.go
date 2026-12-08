package loki

import (
	"context"
	"errors"
	"slices"
	"testing"
)

func TestAssumptions(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b, c := must(m.NewBool()), must(m.NewBool()), must(m.NewBool())
	noErr(t, m.AddClause(-a, -b)) // not both
	ctx := context.Background()

	if r := must(m.SolveAssuming(ctx, []Lit{a}, nil)); r != Sat || must(m.Value(b)) {
		t.Fatalf("assuming a: got %v, b %v; want Sat, b false", r, must(m.Value(b)))
	}
	if r := must(m.SolveAssuming(ctx, []Lit{a, c, b}, nil)); r != Unsat {
		t.Fatalf("assuming a and b: got %v, want Unsat", r)
	}
	if !must(m.Failed(a)) || !must(m.Failed(b)) || must(m.Failed(c)) {
		t.Fatal("want a and b to blame, not c")
	}
	if names := must(m.BrokenRules()); len(names) != 0 {
		t.Fatalf("broken rules %v, want none", names)
	}
	// Assumptions last one solve.
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	var e *Error
	if _, err := m.Failed(a); !errors.As(err, &e) || e.Code != -4 {
		t.Fatalf("Failed after Sat: got %v, want LOKI_ERR_NO_SOLUTION", err)
	}
	if _, err := m.SolveAssuming(ctx, []Lit{a, 0}, nil); err == nil {
		t.Fatal("assuming literal 0: want an error")
	}
}

func TestRules(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b := must(m.NewBool()), must(m.NewBool())
	label := must(m.Rule("a off", func() error { return m.AddClause(-a) }))
	if label <= b {
		t.Fatalf("label %d: want a new variable", label)
	}
	must(m.Rule("need a", func() error { return m.AddLinear([]Lit{a, b}, []int64{2, 1}, Ge, 2) }))
	must(m.Rule("unrelated", func() error { return m.AddClause(b) }))

	// The rule ends even when adding to it fails.
	if _, err := m.Rule("bad", func() error { return m.AddClause(99) }); err == nil {
		t.Fatal("a failing rule body: want its error")
	}
	if err := m.EndRule(); err == nil {
		t.Fatal("EndRule with no rule open: want an error")
	}
	noErr(t, func() error { _, err := m.BeginRule("outer"); return err }())
	if _, err := m.BeginRule("nested"); err == nil {
		t.Fatal("nested rule: want an error")
	}
	noErr(t, m.EndRule())

	if r := must(m.Solve()); r != Unsat {
		t.Fatalf("got %v, want Unsat", r)
	}
	names := must(m.BrokenRules())
	slices.Sort(names)
	if !slices.Equal(names, []string{"a off", "need a"}) {
		t.Fatalf("broken rules %v, want a off and need a", names)
	}
	if !must(m.Failed(label)) {
		t.Fatal("a broken rule's label is a failed assumption")
	}
}

func TestHints(t *testing.T) {
	m := NewModel()
	defer m.Close()
	var want []Lit
	for i := range 12 {
		l := must(m.NewBool())
		if i%2 == 0 {
			l = -l
		}
		want = append(want, l)
		noErr(t, m.AddHint(l))
	}
	x := must(m.NewInt(0, 50))
	noErr(t, m.AddIntHint(x, 31))
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	for _, l := range want {
		if !must(m.Value(l)) {
			t.Fatalf("%d ignored its hint", l)
		}
	}
	if v := must(m.IntValue(x)); v != 31 {
		t.Fatalf("x = %d, want the hinted 31", v)
	}
	if err := m.AddHint(99); err == nil {
		t.Fatal("hint for a missing variable: want an error")
	}
	if err := m.AddIntHint(7, 1); err == nil {
		t.Fatal("hint for a missing integer: want an error")
	}
}

func TestMinimizeLex(t *testing.T) {
	m := NewModel()
	defer m.Close()
	x, y := must(m.NewInt(0, 9)), must(m.NewInt(0, 9))
	noErr(t, m.AddIntLinear([]IntVar{x, y}, nil, Ge, 10))
	ctx := context.Background()

	// The smallest x + y, then the largest y among those.
	goals := []Goal{{Vars: []IntVar{x, y}}, {Vars: []IntVar{y}, Coefs: []int64{-1}}}
	if r := must(m.MinimizeLex(ctx, goals, nil)); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	if g0, g1 := must(m.GoalValue(0)), must(m.GoalValue(1)); g0 != 10 || g1 != -9 {
		t.Fatalf("goals %d, %d; want 10, -9", g0, g1)
	}
	if must(m.IntValue(x)) != 1 || !must(m.Optimal()) || must(m.ObjectiveValue()) != 10 {
		t.Fatal("want x = 1, proven, objective 10")
	}
	if _, err := m.GoalValue(2); err == nil {
		t.Fatal("goal 2 of 2: want an error")
	}
	if _, err := m.MinimizeLex(ctx, nil, nil); err == nil {
		t.Fatal("no goals: want an error")
	}
	if _, err := m.MinimizeLex(ctx, []Goal{{Lits: []Lit{1}, Weights: []int64{1, 2}}}, nil); err == nil {
		t.Fatal("two weights for one literal: want an error")
	}
}

// What a model's solver learns carries over between solves with different
// assumptions: the second proof of the same Unsat core needs no conflicts.
func TestSolverIsKept(t *testing.T) {
	m := NewModel()
	defer m.Close()
	off := pigeons(t, m, 7, true)
	ctx := context.Background()
	held := make([]Lit, len(off))
	for i, l := range off {
		held[i] = -l
	}
	if r := must(m.SolveAssuming(ctx, held, nil)); r != Unsat {
		t.Fatalf("no pigeon let off: got %v, want Unsat", r)
	}
	// With the core learned, a conflict limit of 1 is enough the second time.
	if r := must(m.SolveAssuming(ctx, held, &Options{MaxConflicts: 1})); r != Unsat {
		t.Fatalf("again, limited: got %v, want Unsat from what it learned", r)
	}
}
