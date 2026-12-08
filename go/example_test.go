package loki_test

import (
	"fmt"

	"github.com/akthe-at/loki/go"
)

func Example() {
	m := loki.NewModel()
	defer m.Close()

	a, _ := m.NewBool()
	b, _ := m.NewBool()
	_ = m.AddClause(a, b) // a or b
	_ = m.AddClause(-a)   // not a

	r, _ := m.Solve()
	va, _ := m.Value(a)
	vb, _ := m.Value(b)
	fmt.Println(r, va, vb)

	_ = m.AddClause(a, 7) // there is no variable 7
	err := m.AddClause(a, 7)
	fmt.Println(err)
	// Output:
	// Sat false true
	// loki_add_clause: no literal 7 in a model with 2 variables
}
