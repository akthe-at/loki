package knapsack

import loki "../.."
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:time"

// Loading a van: how many of each product to take so the load is worth the
// most, without going over the van's weight limit. A roof box adds room but
// costs money to rent. Every answer is checked against brute force when
// there are few enough loads to try them all.
//
//	odin run examples/knapsack
//	odin run examples/knapsack -- --random 12 --seed 3
//
// --random n makes n products with weights 1..100, values 1..100 and stock
// 1..20, and a van that holds a third of everything.
Product :: struct {
	name:   string,
	weight: int, // kg
	value:  int, // $
	stock:  int, // at most this many
}

Van :: struct {
	products: []Product,
	capacity: int, // kg
	roof:     int, // kg the roof box adds; 0 for no roof box
	rent:     int, // $ the roof box costs
}

BRUTE_FORCE_MAX :: 5_000_000 // loads to try, at most

main :: proc() {
	van := Van {
		products = {
			{"tents", 9, 40, 4},
			{"stoves", 4, 22, 5},
			{"lanterns", 2, 9, 6},
			{"kayak", 23, 95, 1},
			{"coolers", 6, 25, 3},
		},
		capacity = 60,
		roof     = 20,
		rent     = 15,
	}

	random_n, seed := 0, 1
	for i := 1; i + 1 < len(os.args); i += 2 {
		n, ok := strconv.parse_int(os.args[i + 1])
		switch {
		case !ok:
			fmt.eprintln("not a number:", os.args[i + 1])
			os.exit(2)
		case os.args[i] == "--random":
			random_n = n
		case os.args[i] == "--seed":
			seed = n
		case:
			fmt.eprintln("unknown flag:", os.args[i])
			os.exit(2)
		}
	}
	if random_n > 0 {
		van = random_van(random_n, u64(seed))
	}
	defer if random_n > 0 {
		delete(van.products)
	}

	m: loki.Model
	defer loki.model_destroy(&m)

	// take[i]: how many of product i go in the van; roof: 1 if we rent the box
	take := make([]loki.Int_Var, len(van.products))
	defer delete(take)
	weights := make([]int, len(van.products) + 1)
	defer delete(weights)
	for p, i in van.products {
		take[i] = loki.new_int_var(&m, 0, p.stock)
		weights[i] = p.weight
	}
	roof := loki.new_int_var(&m, 0, 1)

	// weights of the load <= capacity + roof * extra room
	vars := make([]loki.Int_Var, len(take) + 1)
	defer delete(vars)
	copy(vars, take)
	vars[len(take)] = roof
	weights[len(take)] = -van.roof
	loki.add_int_linear(&m, vars, weights, .Le, van.capacity)

	// value of the load - the rent
	values := make([]int, len(take) + 1)
	defer delete(values)
	for p, i in van.products {
		values[i] = p.value
	}
	values[len(take)] = -van.rent
	goal := loki.Goal {
		vars  = vars,
		coefs = values,
	}

	start := time.now()
	result, best, solution := loki.model_maximize(&m, goal)
	defer delete(solution)
	took := time.since(start)
	if result != .Sat {
		fmt.println(result)
		return
	}

	fmt.printf("best load: $%d (%.3f s)\n", best, time.duration_seconds(took))
	load, worth := 0, 0
	for p, i in van.products {
		n := loki.int_value(&m, take[i], solution)
		if n > 0 && random_n == 0 {
			fmt.printf("  %d x %-9s %3d kg  $%d\n", n, p.name, n * p.weight, n * p.value)
		}
		load += n * p.weight
		worth += n * p.value
	}
	rented := loki.int_value(&m, roof, solution) == 1
	if rented {
		worth -= van.rent
	}
	room := van.capacity + (van.roof if rented else 0)
	fmt.printf("  load %d of %d kg%s\n", load, room, ", roof box rented" if rented else "")

	// independent check: the answer is a real load worth what loki says
	if load > room || worth != best {
		fmt.eprintln("WRONG: the solution doesn't add up")
		os.exit(1)
	}
	if brute, ok := brute_force(van); ok {
		if brute != best {
			fmt.eprintf("WRONG: brute force says $%d\n", brute)
			os.exit(1)
		}
		fmt.println("  brute force agrees")
	} else {
		fmt.println("  too many loads to brute force")
	}
}

// random_van makes n products from a small xorshift generator, so a seed
// always gives the same van.
random_van :: proc(n: int, seed: u64) -> Van {
	state := seed * 0x9E3779B97F4A7C15 | 1
	next :: proc(state: ^u64, n: int) -> int {
		state^ ~= state^ << 13
		state^ ~= state^ >> 7
		state^ ~= state^ << 17
		return int(state^ % u64(n))
	}
	products := make([]Product, n)
	total := 0
	for &p in products {
		p = {"", 1 + next(&state, 100), 1 + next(&state, 100), 1 + next(&state, 20)}
		total += p.weight * p.stock
	}
	return Van{products = products, capacity = total / 3, roof = total / 10, rent = 50}
}

// brute_force tries every load, with and without the roof box, and returns
// the best value; ok is false when there are more than BRUTE_FORCE_MAX loads.
brute_force :: proc(van: Van) -> (best: int, ok: bool) {
	loads := 2
	for p in van.products {
		loads *= p.stock + 1
		if loads > BRUTE_FORCE_MAX {
			return 0, false
		}
	}
	count := make([]int, len(van.products))
	defer delete(count)
	for {
		load, worth := 0, 0
		for p, i in van.products {
			load += count[i] * p.weight
			worth += count[i] * p.value
		}
		if load <= van.capacity {
			best = max(best, worth)
		} else if load <= van.capacity + van.roof {
			best = max(best, worth - van.rent)
		}
		// next load, like an odometer
		i := 0
		for i < len(count) {
			count[i] += 1
			if count[i] <= van.products[i].stock {
				break
			}
			count[i] = 0
			i += 1
		}
		if i == len(count) {
			return best, true
		}
	}
}
