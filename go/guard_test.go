package loki

import (
	"fmt"
	"os"
	"sync"
	"testing"
)

// freed remembers each freed handle while the tests run. A second free of the
// same handle is counted and not passed on, so it fails a test instead of
// crashing the run. NewModel can hand a freed address out again, so a new
// model's handle is forgotten here when it's made (see TestMain).
var (
	freedMu sync.Mutex
	freed   = map[handle]bool{}
	twice   int
)

func guardFree(h handle) {
	freedMu.Lock()
	defer freedMu.Unlock()
	if freed[h] {
		twice++
		return
	}
	freed[h] = true
	cFree(h)
}

func forget(h handle) {
	freedMu.Lock()
	delete(freed, h)
	freedMu.Unlock()
}

func freedTwice() int {
	freedMu.Lock()
	defer freedMu.Unlock()
	return twice
}

func TestMain(m *testing.M) {
	freeModel = guardFree
	newHook = forget
	code := m.Run()
	if code == 0 && freedTwice() > 0 {
		fmt.Fprintf(os.Stderr, "FAIL: %d models were freed twice\n", freedTwice())
		code = 1
	}
	os.Exit(code)
}
