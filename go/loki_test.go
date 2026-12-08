package loki

import (
	"errors"
	"math/rand/v2"
	"runtime"
	"sync"
	"testing"
	"time"
)

// must returns v, or panics on an error: the test fails at once with the
// error's message. (Go can't pass f()'s two results along with a *testing.T.)
func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

func noErr(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestSolvesAndReadsValues(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a, b := must(m.NewBool()), must(m.NewBool())
	if a != 1 || b != 2 {
		t.Fatalf("variables %d, %d; want 1, 2", a, b)
	}
	noErr(t, m.AddClause(a, b))
	noErr(t, m.AddClause(-a))
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	if must(m.Value(a)) || !must(m.Value(b)) || must(m.Value(-b)) {
		t.Fatal("want a false, b true")
	}
	noErr(t, m.AddClause(-b))
	if r := must(m.Solve()); r != Unsat {
		t.Fatalf("got %v, want Unsat", r)
	}
}

func TestAtMostOneAllowsNone(t *testing.T) {
	m := NewModel()
	defer m.Close()
	ls := []Lit{must(m.NewBool()), must(m.NewBool()), must(m.NewBool())}
	noErr(t, m.AddAtMostOne(ls))
	for _, l := range ls {
		noErr(t, m.AddClause(-l))
	}
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("at most one of none: got %v", r)
	}
	noErr(t, m.AddExactlyOne(ls))
	if r := must(m.Solve()); r != Unsat {
		t.Fatalf("exactly one of none: got %v", r)
	}
}

func TestErrorsCarryCodeAndMessage(t *testing.T) {
	m := NewModel()
	defer m.Close()
	a := must(m.NewBool())
	must(m.NewBool())

	err := m.AddClause(a, 7)
	var le *Error
	if !errors.As(err, &le) || le.Code != -2 {
		t.Fatalf("got %v, want a -2 *Error", err)
	}
	if want := "loki_add_clause: no literal 7 in a model with 2 variables"; le.Message != want {
		t.Fatalf("message %q, want %q", le.Message, want)
	}
	if _, err := m.Value(a); err == nil || err.Error() != "loki_value: no solution to read" {
		t.Fatalf("got %v", err)
	}
	if _, err := m.NewInt(3, 2); err == nil || err.Error() != "loki_new_int: empty domain 3..2" {
		t.Fatalf("got %v", err)
	}
	if err := m.AddLinear([]Lit{a}, nil, 0, 1); !errors.As(err, &le) || le.Code != -7 {
		t.Fatalf("op 0: got %v", err)
	}
	if err := m.AddLinear([]Lit{a}, []int64{1, 2}, Le, 1); err == nil {
		t.Fatal("two weights for one literal accepted")
	}
	if _, err := m.IntGe(5, 1); !errors.As(err, &le) || le.Code != -6 {
		t.Fatalf("IntGe(5): got %v", err)
	}
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("refused calls changed the model: %v", r)
	}
}

func TestClosedModel(t *testing.T) {
	m := NewModel()
	m.Close()
	m.Close() // twice is fine
	if _, err := m.NewBool(); !errors.Is(err, ErrClosed) {
		t.Fatalf("got %v, want ErrClosed", err)
	}
	if _, err := m.Solve(); !errors.Is(err, ErrClosed) {
		t.Fatalf("got %v, want ErrClosed", err)
	}
}

func TestVan(t *testing.T) {
	m := NewModel()
	defer m.Close()
	x, y := must(m.NewInt(0, 4)), must(m.NewInt(0, 5))
	noErr(t, m.AddIntLinear([]IntVar{x, y}, []int64{3, 2}, Le, 14))
	worth := Goal{Vars: []IntVar{x, y}, Coefs: []int64{5, 3}}
	if r := must(m.Maximize(worth)); r != Sat {
		t.Fatalf("got %v", r)
	}
	if v := must(m.ObjectiveValue()); v != 23 {
		t.Fatalf("best %d, want 23", v)
	}
	if must(m.IntValue(x)) != 4 || must(m.IntValue(y)) != 1 {
		t.Fatal("want x = 4, y = 1")
	}

	roof := must(m.NewBool())
	xLe2 := must(m.IntLe(x, 2))
	if xLe2 >= 0 {
		t.Fatalf("[x <= 2] = %d, want a negative literal", xLe2)
	}
	noErr(t, m.AddClause(-roof, xLe2))
	noErr(t, m.AddLinear([]Lit{roof, xLe2}, nil, Ge, 1))
	must(m.Maximize(worth))
	if v := must(m.ObjectiveValue()); v != 22 {
		t.Fatalf("best with x <= 2: %d, want 22", v)
	}
}

func TestIntLiterals(t *testing.T) {
	m := NewModel()
	defer m.Close()
	x := must(m.NewInt(0, 10))
	noErr(t, m.AddClause(must(m.IntGe(x, 4))))
	noErr(t, m.AddClause(must(m.IntLe(x, 6))))
	noErr(t, m.AddClause(-must(m.IntEq(x, 5))))
	must(m.Maximize(Goal{Vars: []IntVar{x}}))
	if v := must(m.ObjectiveValue()); v != 6 {
		t.Fatalf("max %d, want 6", v)
	}
	must(m.Minimize(Goal{Vars: []IntVar{x}}))
	if v := must(m.IntValue(x)); v != 4 {
		t.Fatalf("min %d, want 4", v)
	}
	must(m.Solve())
	if _, err := m.ObjectiveValue(); err == nil {
		t.Fatal("a plain solve kept an objective value")
	}
}

func TestOptimizeMatchesBruteForce(t *testing.T) {
	rng := rand.New(rand.NewPCG(5, 5))
	for round := range 100 {
		lo := [2]int64{rng.Int64N(4) - 2, rng.Int64N(3) - 1}
		hi := [2]int64{lo[0] + rng.Int64N(4), lo[1] + rng.Int64N(4)}
		cs := []int64{rng.Int64N(7) - 3, rng.Int64N(7) - 3}
		k := rng.Int64N(7) - 3
		op := []Op{Le, Ge, Eq}[rng.IntN(3)]
		ow := []int64{rng.Int64N(9) - 4, rng.Int64N(9) - 4}
		oc := []int64{rng.Int64N(9) - 4, rng.Int64N(9) - 4}
		maximize := rng.IntN(2) == 0

		found, best := false, int64(0)
		for a := lo[0]; a <= hi[0]; a++ {
			for b := lo[1]; b <= hi[1]; b++ {
				s := cs[0]*a + cs[1]*b
				if (op == Le && s > k) || (op == Ge && s < k) || (op == Eq && s != k) {
					continue
				}
				for bits := range int64(4) {
					v := ow[0]*(bits&1) + ow[1]*(bits>>1) + oc[0]*a + oc[1]*b
					if !found || (maximize && v > best) || (!maximize && v < best) {
						found, best = true, v
					}
				}
			}
		}

		m := NewModel()
		xs := []IntVar{must(m.NewInt(lo[0], hi[0])), must(m.NewInt(lo[1], hi[1]))}
		ps := []Lit{must(m.NewBool()), must(m.NewBool())}
		noErr(t, m.AddIntLinear(xs, cs, op, k))
		g := Goal{Lits: ps, Weights: ow, Vars: xs, Coefs: oc}
		f := m.Minimize
		if maximize {
			f = m.Maximize
		}
		r := must(f(g))
		switch {
		case !found && r != Unsat:
			t.Fatalf("round %d: got %v, want Unsat", round, r)
		case found && r != Sat:
			t.Fatalf("round %d: got %v, want Sat", round, r)
		case found:
			if v := must(m.ObjectiveValue()); v != best {
				t.Fatalf("round %d: objective %d, brute force %d", round, v, best)
			}
		}
		m.Close()
	}
}

// Models in separate goroutines don't share anything.
func TestModelsInParallel(t *testing.T) {
	var wg sync.WaitGroup
	errs := make(chan error, 8)
	for n := 4; n < 12; n++ {
		wg.Go(func() {
			m := NewModel()
			defer m.Close()
			x := make([]IntVar, n)
			for i := range x {
				v, err := m.NewInt(0, int64(n))
				if err != nil {
					errs <- err
					return
				}
				x[i] = v
			}
			if err := m.AddIntLinear(x, nil, Eq, int64(n)); err != nil {
				errs <- err
				return
			}
			if r, err := m.Maximize(Goal{Vars: x[:1]}); err != nil || r != Sat {
				errs <- errors.Join(err, errors.New("not Sat"))
				return
			}
			if v, _ := m.ObjectiveValue(); v != int64(n) {
				errs <- errors.New("wrong maximum")
			}
		})
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Error(err)
	}
}

// Every model is freed exactly once: by Close, or by the cleanup when the
// garbage collector finds it unreachable.
func TestEveryModelIsFreed(t *testing.T) {
	waitLive := func(want int64) {
		t.Helper()
		deadline := time.Now().Add(5 * time.Second)
		for live.Load() != want {
			if time.Now().After(deadline) {
				t.Fatalf("%d models alive, want %d", live.Load(), want)
			}
			runtime.GC()
			time.Sleep(time.Millisecond)
		}
	}
	waitLive(0) // models from earlier tests
	m := NewModel()
	m.Close()
	m.Close()
	waitLive(0)

	func() {
		m := NewModel()
		must(m.NewBool())
	}() // never closed: the cleanup frees it
	waitLive(0)
	if n := freedTwice(); n > 0 {
		t.Fatalf("%d models were freed twice", n)
	}
}
