package roster

import (
	"context"
	"errors"
	"slices"
	"testing"
	"time"
)

func swap() Schedule {
	w := Limits{Lower: Load{8, 1}, Upper: Load{8, 1}}
	return Schedule{Shifts: []Shift{{Start: 0, End: 8}, {Start: 24, End: 32}}, Workers: []Limits{w, w}, Points: [][]int8{{0, 3}, {3, 0}}, Weekly: 1, Rest: 8}
}

func TestSwap(t *testing.T) {
	s := swap()
	original := []int32{0, 1}
	out, err := s.Repair(t.Context(), original, Options{Rounds: 10, Seed: 1})
	if err != nil || !slices.Equal(out.Owners, []int32{1, 0}) || out.Gain != 6 || out.Score != 6 || out.UpperBound != 6 || out.Proven != 10 || out.Screened != 9 || out.Improvements != 1 || original[0] != 0 {
		t.Fatalf("%+v %v", out, err)
	}
	s.Points = [][]int8{{1, 1}, {1, 1}}
	out, err = s.Repair(t.Context(), original, Options{Team: []int32{1, 0}, Released: []int32{0, 1}, Reference: []int32{1, 0}})
	if err != nil || out.Gain != 0 || out.Proven != 1 || !slices.Equal(out.Owners, []int32{1, 0}) || out.Solves != 1 {
		t.Fatalf("%+v %v", out, err)
	}
}

func TestFixedAndInvalid(t *testing.T) {
	s := swap()
	owners := []int32{0, 1}
	opts := Options{Team: []int32{0, 1}, Released: []int32{1}}
	out, err := s.Repair(t.Context(), owners, opts)
	if err != nil || out.Gain != 0 || out.Proven != 1 || !slices.Equal(out.Owners, owners) {
		t.Fatalf("%+v %v", out, err)
	}
	for _, bad := range []Options{{Released: []int32{0}}, {Team: []int32{0, 0}}, {PerWorker: 9}, {Reference: []int32{}}, {Rounds: -1}} {
		if _, err := s.Repair(t.Context(), owners, bad); err == nil {
			t.Errorf("accepted %+v", bad)
		}
	}
	s.Points[0][0] = -1
	if _, err := s.Repair(t.Context(), owners, opts); err == nil {
		t.Fatal("accepted unavailable worker")
	}
}

func TestCancellation(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Millisecond)
	defer cancel()
	_, err := swap().Repair(ctx, []int32{0, 1}, Options{Rounds: 100000000})
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("cancellation: %v", err)
	}
}
