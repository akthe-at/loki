// Preserve the benchmark's private entry point over the shared certificate.
package screen

import "base:runtime"
import shared "../../../scheduling/screen"

Job :: shared.Job
Candidate :: shared.Candidate
evaluate :: shared.evaluate

@(export)
ed_priced :: proc "c" (data: [^]Job, n, size: i32, slack: [^][4][2]i32, rest, refine: i32) -> i32 {
	context = runtime.default_context()
	return evaluate(data, n, size, slack, rest, refine, nil)
}
