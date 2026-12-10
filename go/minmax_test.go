package loki

import (
	"context"
	"errors"
	"math"
	"slices"
	"testing"
)

func TestModelingHelpers(t *testing.T) {
	m := NewModel()
	defer m.Close()
	x, y := must(m.NewInt(-5, -5)), must(m.NewInt(-2, -2))
	largest, smallest := must(m.NewInt(-10, 10)), must(m.NewInt(-10, 10))
	signed, magnitude := must(m.NewInt(-3, 3)), must(m.NewInt(0, 10))
	worked, off := must(m.NewBool()), must(m.NewBool())
	total := must(m.NewInt(0, 30))
	noErr(t, m.AddMaxEquality(largest, []IntVar{x, y}))
	noErr(t, m.AddMinEquality(smallest, []IntVar{x, y}))
	noErr(t, m.AddAbsEquality(magnitude, signed))
	noErr(t, m.AddClause(worked))
	noErr(t, m.AddClause(-off))
	noErr(t, m.AddMixedLinear([]Lit{worked, off}, []int64{8, 12}, []IntVar{x, total}, []int64{-2, -1}, Eq, 0))

	for _, value := range []int64{-3, 0, 3} {
		lit := must(m.IntEq(signed, value))
		if r := must(m.SolveAssuming(context.Background(), []Lit{lit}, nil)); r != Sat {
			t.Fatalf("input %d: got %v, want Sat", value, r)
		}
		got := [4]int64{must(m.IntValue(largest)), must(m.IntValue(smallest)), must(m.IntValue(magnitude)), must(m.IntValue(total))}
		want := [4]int64{-2, -5, max(value, -value), 18}
		if got != want {
			t.Errorf("input %d: max, min, abs, sum = %v, want %v", value, got, want)
		}
	}
}

func TestModelingHelperValidation(t *testing.T) {
	m := NewModel()
	defer m.Close()
	x, lit := must(m.NewInt(0, 1)), must(m.NewBool())
	if r := must(m.Solve()); r != Sat {
		t.Fatalf("got %v, want Sat", r)
	}
	for _, tc := range []struct {
		name string
		err  error
		code int
	}{
		{"empty max", m.AddMaxEquality(x, nil), -7},
		{"empty min", m.AddMinEquality(x, nil), -7},
		{"invalid max target", m.AddMaxEquality(-1, []IntVar{x}), -6},
		{"invalid min input", m.AddMinEquality(x, []IntVar{-1}), -6},
		{"invalid abs input", m.AddAbsEquality(x, -1), -6},
		{"invalid mixed variable", m.AddMixedLinear([]Lit{lit}, nil, []IntVar{-1}, nil, Eq, 0), -6},
		{"invalid mixed literal", m.AddMixedLinear([]Lit{0}, nil, []IntVar{x}, nil, Eq, 0), -2},
		{"invalid mixed op", m.AddMixedLinear([]Lit{lit}, nil, []IntVar{x}, nil, Op(0), 0), -7},
		{"mixed overflow", m.AddMixedLinear([]Lit{lit}, []int64{math.MaxInt64}, []IntVar{x}, nil, Eq, 0), -8},
	} {
		var err *Error
		if !errors.As(tc.err, &err) || err.Code != tc.code {
			t.Errorf("%s: got %v, want error code %d", tc.name, tc.err, tc.code)
		}
	}
	if m.AddMixedLinear([]Lit{lit}, []int64{}, []IntVar{x}, nil, Eq, 0) == nil {
		t.Error("accepted a missing weight")
	}
	if m.AddMixedLinear([]Lit{lit}, nil, []IntVar{x}, []int64{1, 2}, Eq, 0) == nil {
		t.Error("accepted an extra coefficient")
	}
	_, err := m.IntValue(x)
	noErr(t, err)
}

func TestModelingHelpersInsideRules(t *testing.T) {
	for _, kind := range []string{"max", "min", "abs", "mixed"} {
		t.Run(kind, func(t *testing.T) {
			m := NewModel()
			defer m.Close()
			x, target := must(m.NewInt(0, 0)), must(m.NewInt(-2, 2))
			lit := must(m.NewBool())
			noErr(t, m.AddClause(lit))
			must(m.Rule("helper", func() error {
				switch kind {
				case "max":
					return m.AddMaxEquality(target, []IntVar{x})
				case "min":
					return m.AddMinEquality(target, []IntVar{x})
				case "abs":
					return m.AddAbsEquality(target, x)
				default:
					return m.AddMixedLinear([]Lit{lit}, nil, []IntVar{target}, nil, Eq, 1)
				}
			}))
			if r := must(m.Solve()); r != Sat {
				t.Fatalf("got %v, want Sat", r)
			}
			if value := must(m.IntValue(target)); value != 0 {
				t.Fatalf("target = %d, want 0", value)
			}
			pin := int64(1)
			if kind == "min" {
				pin = -1
			}
			must(m.Rule("pin", func() error { return m.AddIntLinear([]IntVar{target}, nil, Eq, pin) }))
			if r := must(m.Solve()); r != Unsat {
				t.Fatalf("got %v, want Unsat", r)
			}
			rules := must(m.BrokenRules())
			slices.Sort(rules)
			if !slices.Equal(rules, []string{"helper", "pin"}) {
				t.Fatalf("broken rules %q, want helper and pin", rules)
			}
		})
	}
}
