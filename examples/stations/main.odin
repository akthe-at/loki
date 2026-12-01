package stations

import loki "../.."
import "core:fmt"

// Where to build fire stations: every town must have a station that can reach
// it, and each site has a building cost. Find the cheapest set of sites.
//
//	odin run examples/stations
main :: proc() {
	towns := [?]string{"Ashby", "Brook", "Corfe", "Dunmore", "Elton", "Fenwick", "Garth"}
	Site :: struct {
		name:    string,
		cost:    int, // in $100k
		reaches: []int, // towns, by index
	}
	sites := [?]Site {
		{"north hill", 4, {0, 1, 2}},
		{"river road", 3, {1, 3}},
		{"old mill", 5, {2, 3, 4, 5}},
		{"crossroads", 6, {0, 3, 4, 6}},
		{"harbour", 2, {5, 6}},
		{"west farm", 3, {0, 4}},
	}

	m: loki.Model
	defer loki.model_destroy(&m)

	build: [len(sites)]loki.Literal // build[s]: a station goes on site s
	costs: [len(sites)]int
	for &b, s in build {
		b = loki.new_bool_var(&m)
		costs[s] = sites[s].cost
	}

	// every town is reached by at least one built site
	for town, t in towns {
		reach: [dynamic]loki.Literal
		defer delete(reach)
		for site, s in sites {
			for r in site.reaches {
				if r == t {
					append(&reach, build[s])
				}
			}
		}
		if len(reach) == 0 {
			fmt.eprintln("no site reaches", town)
			return
		}
		loki.add_clause(&m, ..reach[:])
	}

	result, cost, solution := loki.model_minimize(&m, {lits = build[:], weights = costs[:]})
	defer delete(solution)
	if result != .Sat {
		fmt.println(result)
		return
	}

	fmt.printf("cheapest: $%d.%dM\n", cost / 10, cost % 10)
	for site, s in sites {
		if loki.lit_is_true(build[s], solution) {
			fmt.printf("  %-11s $%dk\n", site.name, site.cost * 100)
		}
	}
}
