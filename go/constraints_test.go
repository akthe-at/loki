package loki

import (
	"errors"
	"slices"
	"testing"
)

func TestAutomatonAndDistinctValues(t *testing.T) {
	m := NewModel()
	defer m.Close()
	const large = 1 << 35
	xs := []IntVar{must(m.NewInt(-large, -large)), must(m.NewInt(1, 2)), must(m.NewInt(1, 2))}
	edges := []Transition{{0, -large, 1}, {1, 1, 2}, {2, 1, 3}, {2, 2, 3}}
	noErr(t, m.AddAutomaton(xs, 4, 0, []int32{3}, edges))
	noErr(t, m.AddAllDifferent(xs))
	if must(m.Solve()) != Sat || must(m.IntValue(xs[2])) != 2 {
		t.Fatal("expected the sequence -2^35, 1, 2")
	}
	if m.AddAutomaton(xs, 1, 0, []int32{1}, nil) == nil || m.AddAllDifferent([]IntVar{-1}) == nil {
		t.Fatal("accepted invalid input")
	}
	if must(m.IntValue(xs[2])) != 2 {
		t.Fatal("lost previous solution")
	}
	must(m.Rule("distinct", func() error { return m.AddAllDifferent([]IntVar{xs[0], xs[0]}) }))
	if must(m.Solve()) != Unsat || !slices.Equal(must(m.BrokenRules()), []string{"distinct"}) {
		t.Fatal("expected distinct rule to fail")
	}
}

func TestEmptyAutomaton(t *testing.T) {
	m := NewModel()
	defer m.Close()
	noErr(t, m.AddAllDifferent(nil))
	noErr(t, m.AddAutomaton(nil, 1, 0, []int32{0}, nil))
	if must(m.Solve()) != Sat {
		t.Fatal("accepting start rejected")
	}
	noErr(t, m.AddAutomaton(nil, 1, 0, nil, nil))
	if must(m.Solve()) != Unsat {
		t.Fatal("missing accepting state")
	}
	m.Close()
	if !errors.Is(m.AddAllDifferent(nil), ErrClosed) || !errors.Is(m.AddAutomaton(nil, 1, 0, nil, nil), ErrClosed) {
		t.Fatal("expected ErrClosed")
	}
}
