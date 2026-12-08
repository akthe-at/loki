// Command nqueens places n queens on an n x n board through loki, so that no
// two attack each other, then checks the board independently.
//
//	go run ./examples/nqueens [n]
package main

import (
	"fmt"
	"os"
	"strconv"

	"github.com/akthe-at/loki/go"
)

func solve(n int) ([][]bool, error) {
	m := loki.NewModel()
	defer m.Close()

	q := make([][]loki.Lit, n)
	for r := range q {
		q[r] = make([]loki.Lit, n)
		for c := range q[r] {
			l, err := m.NewBool()
			if err != nil {
				return nil, err
			}
			q[r][c] = l
		}
	}
	line := func(keep func(r, c int) bool) []loki.Lit {
		var ls []loki.Lit
		for r := 0; r < n; r++ {
			for c := 0; c < n; c++ {
				if keep(r, c) {
					ls = append(ls, q[r][c])
				}
			}
		}
		return ls
	}
	for i := 0; i < n; i++ {
		if err := m.AddExactlyOne(line(func(r, c int) bool { return r == i })); err != nil {
			return nil, err
		}
		if err := m.AddExactlyOne(line(func(r, c int) bool { return c == i })); err != nil {
			return nil, err
		}
	}
	for d := -(n - 1); d < n; d++ {
		if err := m.AddAtMostOne(line(func(r, c int) bool { return r-c == d })); err != nil {
			return nil, err
		}
	}
	for d := 0; d < 2*n-1; d++ {
		if err := m.AddAtMostOne(line(func(r, c int) bool { return r+c == d })); err != nil {
			return nil, err
		}
	}

	res, err := m.Solve()
	if err != nil || res != loki.Sat {
		return nil, err
	}
	board := make([][]bool, n)
	for r := range board {
		board[r] = make([]bool, n)
		for c := range board[r] {
			if board[r][c], err = m.Value(q[r][c]); err != nil {
				return nil, err
			}
		}
	}
	return board, nil
}

// check uses only the board: n queens, no two sharing a row, column or diagonal.
func check(board [][]bool) bool {
	type pos struct{ r, c int }
	var qs []pos
	for r, row := range board {
		for c, on := range row {
			if on {
				qs = append(qs, pos{r, c})
			}
		}
	}
	if len(qs) != len(board) {
		return false
	}
	for i, a := range qs {
		for _, b := range qs[i+1:] {
			dr, dc := a.r-b.r, a.c-b.c
			if dr == 0 || dc == 0 || dr == dc || dr == -dc {
				return false
			}
		}
	}
	return true
}

func main() {
	n := 8
	if len(os.Args) > 1 {
		v, err := strconv.Atoi(os.Args[1])
		if err != nil || v < 1 {
			fmt.Fprintln(os.Stderr, "usage: nqueens [board size >= 1]")
			os.Exit(2)
		}
		n = v
	}
	board, err := solve(n)
	if err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
	if board == nil {
		fmt.Printf("no way to place %d queens\n", n)
		os.Exit(1)
	}
	if n <= 20 {
		for _, row := range board {
			for _, on := range row {
				if on {
					fmt.Print("Q ")
				} else {
					fmt.Print(". ")
				}
			}
			fmt.Println()
		}
	}
	if check(board) {
		fmt.Println("check: ok")
	} else {
		fmt.Println("check: FAILED")
		os.Exit(1)
	}
}
