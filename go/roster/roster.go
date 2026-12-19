// Package roster improves feasible shift assignments with Loki's native
// neighborhood screening and Boolean repair solver. IDs are zero-based.
package roster

/*
#cgo CFLAGS: -I${SRCDIR}/../include
#cgo linux,amd64 LDFLAGS: ${SRCDIR}/../lib/linux_amd64/libloki.a
#cgo linux,arm64 LDFLAGS: ${SRCDIR}/../lib/linux_arm64/libloki.a
#include "loki.h"
*/
import "C"

import (
	"context"
	"errors"
	"math"
	"slices"
	"time"
	"unsafe"
)

// Shift gives hours from a common origin and two 0/1 workload flags.
type Shift struct {
	Start, End, Night, Weekend int32
}

// Load contains hours, shifts, nights and weekend shifts, in that order.
type Load [4]int32

// Limits gives inclusive workload bounds and optional signed selection
// prices in units of 1/360360 of a preference point.
type Limits struct {
	Lower, Upper, Prices Load
}

// Schedule holds chronological shifts and one row of points per shift.
// Points[i][p] is -1 if p is unavailable for i or 0..3 if eligible.
type Schedule struct {
	Shifts  []Shift
	Workers []Limits
	Points  [][]int8
	Weekly  int32 // maximum starts per worker in each 168-hour block
	Rest    int32 // minimum hours between two shifts of the same worker
}

// Options configures a repair. Zero values select one round, up to eight
// shifts per worker, a 12 ms solve limit and no overall deadline.
type Options struct {
	Team                   []int32 // 2..4 distinct workers, or empty for automatic selection
	Released               []int32 // up to 32 increasing shift IDs, requires Team and one round
	Reference              []int32 // optional owner per shift to favor on preference ties
	Rounds, PerWorker      int32
	Seed                   uint64
	TimeLimit, RepairLimit time.Duration
}

// Result contains the new assignment and local search statistics. Proven
// counts neighborhoods with a proven preference optimum. LastBound bounds
// the gain of the last neighborhood relative to its own starting assignment.
// UpperBound bounds the total score across all feasible rosters.
type Result struct {
	Owners                       []int32
	Score, UpperBound, Gain      int64
	Rounds, Screened, Recovered  int64
	Solves, Proven, Improvements int64
	LastBound                    int64
	Stopped                      bool
}

func ids(v []int32) *C.int32_t {
	return (*C.int32_t)(unsafe.Pointer(unsafe.SliceData(v)))
}

// Repair improves a feasible roster without modifying its inputs. When
// canceled during search it returns the best checked assignment and ctx.Err().
func (s Schedule) Repair(ctx context.Context, owners []int32, opts Options) (Result, error) {
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	n, p := len(s.Shifts), len(s.Workers)
	if n < 1 || n > math.MaxInt32 || p < 2 || p > math.MaxInt32 ||
		len(s.Points) != n || len(owners) != n || (opts.Reference != nil && len(opts.Reference) != n) ||
		len(opts.Team) > 4 || len(opts.Released) > 32 {
		return Result{}, errors.New("roster: invalid dimensions")
	}
	for _, row := range s.Points {
		if len(row) != p {
			return Result{}, errors.New("roster: expected one preference per worker")
		}
	}
	shifts := make([]C.loki_shift, n)
	for i, x := range s.Shifts {
		shifts[i] = C.loki_shift{
			start: C.int32_t(x.Start), end: C.int32_t(x.End),
			night: C.int32_t(x.Night), weekend: C.int32_t(x.Weekend),
		}
	}
	workers := make([]C.loki_worker_limits, p)
	for i, w := range s.Workers {
		for k := range w.Lower {
			workers[i].lo[k] = C.int32_t(w.Lower[k])
			workers[i].hi[k] = C.int32_t(w.Upper[k])
			workers[i].price[k] = C.int32_t(w.Prices[k])
		}
	}
	points := make([]int8, 0, n*p)
	for _, row := range s.Points {
		points = append(points, row...)
	}
	if opts.Rounds == 0 {
		opts.Rounds = 1
	}
	if opts.PerWorker == 0 {
		opts.PerWorker = 8
	}
	if opts.RepairLimit == 0 {
		opts.RepairLimit = 12 * time.Millisecond
	}
	o := C.loki_roster_options{
		seed: C.uint64_t(opts.Seed), time_ns: C.int64_t(opts.TimeLimit), repair_ns: C.int64_t(opts.RepairLimit),
		rounds: C.int32_t(opts.Rounds), per_worker: C.int32_t(opts.PerWorker),
		weekly: C.int32_t(s.Weekly), rest: C.int32_t(s.Rest),
	}
	var stop *C.loki_stop
	if ctx.Done() != nil {
		stop = C.loki_stop_new()
		if stop == nil {
			return Result{}, errors.New("roster: cannot allocate stop flag")
		}
		done := make(chan struct{})
		cancel := context.AfterFunc(ctx, func() { C.loki_stop_request(stop); close(done) })
		defer func() {
			if !cancel() {
				<-done
			}
			C.loki_stop_free(stop)
		}()
	}
	out := slices.Clone(owners)
	var stats C.loki_roster_report
	code := C.loki_roster_repair(&shifts[0], C.int32_t(n), &workers[0], C.int32_t(p),
		(*C.int8_t)(unsafe.Pointer(&points[0])), ids(out), ids(opts.Reference),
		ids(opts.Team), C.int32_t(len(opts.Team)), ids(opts.Released), C.int32_t(len(opts.Released)),
		&o, stop, &stats)
	if code != C.LOKI_OK {
		return Result{}, errors.New("roster: invalid roster, infeasible assignment or invalid repair options")
	}
	return Result{
		Owners: out, Score: int64(stats.score), UpperBound: int64(stats.upper_bound),
		Gain: int64(stats.gain), Rounds: int64(stats.rounds),
		Screened: int64(stats.screened), Recovered: int64(stats.recovered), Solves: int64(stats.solves),
		Proven: int64(stats.proven), Improvements: int64(stats.improvements), LastBound: int64(stats.last_bound),
		Stopped: stats.stopped != 0,
	}, ctx.Err()
}
