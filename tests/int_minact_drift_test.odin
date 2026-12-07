package tests

import loki ".."
import "core:testing"

// A conflict in a Boolean linear constraint used to return from propagate
// before the literal's weight reached the integer constraints, though
// backtrack still took it back. The objective bound's minimum activity then
// drifted low and a round under "cost <= best - 1" accepted a worse solution,
// tripping "the cost bound didn't lower the cost". Reduced from a schedule
// objective; the free variables keep the search order that reached the bug.
@(test)
objective_bound_survives_linear_conflicts :: proc(t: ^testing.T) {
	OPB :: `
	* #variable= 2151 #constraint= 2
	+1 ~x1181 +1 ~x1182 +1 ~x1183 +1 ~x1184 +1 ~x1185 +1 ~x1186 +1 ~x1187 +1 ~x1188 +1 ~x1189 +1 ~x1190 +1 ~x1191 +1 ~x1192 +1 ~x1193 +1 ~x1194 +1 ~x1195 +1 ~x1196 +1 ~x1197 +1 ~x1198 +1 ~x1199 +1 ~x1200 +1 ~x1201 +1 ~x1202 +1 ~x1203 +1 ~x1204 +1 ~x1205 +1 ~x1206 +1 ~x1207 +1 ~x1208 +1 ~x1209 +1 ~x1210 +1 ~x1211 +1 ~x1212 +1 ~x1213 +1 ~x1214 +1 ~x1215 +1 ~x1216 +1 ~x1217 +1 ~x1218 +1 ~x1219 +1 ~x1220 +1 ~x1221 +1 ~x1222 +1 ~x1223 +1 ~x1224 +1 ~x1225 +1 ~x1226 +1 ~x1227 +1 ~x1228 +1 ~x1229 +1 ~x1230 +1 ~x1231 +1 ~x1232 +1 ~x1233 +1 ~x1234 +1 ~x1235 +1 ~x1236 +1 ~x1237 +1 ~x1238 +1 ~x1239 +1 ~x1240 +1 ~x1241 +1 ~x1242 +1 ~x1243 +1 ~x1244 +1 ~x1245 +1 ~x1246 +1 ~x1247 +1 ~x1248 +1 ~x1249 +1 ~x1250 >= 57 ;
	+1 x1217 +1 x1218 +1 x1219 +1 x1220 +1 x1221 +1 x1222 +1 x1223 +1 x1224 +1 x1225 +1 x1226 +1 x1227 +1 x1228 +1 x1229 +1 x1230 +1 x1231 +1 x1232 +1 x1233 +1 x1234 +2 ~x2151 >= 2 ;
	min: -1000 x1214 -1500 x1215 -1000 x1233 -2000 x1234 -500 x1242 -1000 x1246 -7000 x2151 ;
`
	m, objective, has_objective, err := loki.parse_opb_model_string(OPB)
	defer loki.model_destroy(&m)
	defer delete(objective.lits)
	defer delete(objective.weights)
	testing.expect_value(t, err, nil)
	testing.expect(t, has_objective)

	search: loki.Search
	result, cost, solution := loki.model_minimize(&m, objective, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, -14000)
	testing.expect(t, search.optimal)
	testing.expect(t, loki.formula_satisfied(m.formula, solution))
}
