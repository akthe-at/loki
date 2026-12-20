"""Exact substitution of one- and two-choice shifts in ED repair models."""

from collections import defaultdict

from checks import require


class Projection:
    """Map a reduced assignment and its objective back to the full release."""

    def __init__(self, problem: tuple) -> None:
        """Keep the hinted literal of each binary choice as its representative."""
        pairs, weights, hints, rows = problem
        choices = defaultdict(list)
        for x, (i, _) in enumerate(pairs):
            choices[i].append(x)
        self.fixed = set()
        self.opposite = {}
        for group in choices.values():
            if len(group) == 1:
                self.fixed.add(group[0])
            elif len(group) == 2:
                a, b = group
                if b in hints:
                    a, b = b, a
                self.opposite[b] = a
        self.kept = [
            x
            for x in range(len(pairs))
            if x not in self.fixed and x not in self.opposite
        ]
        self.positions = {x: k for k, x in enumerate(self.kept)}
        objective, self.offset = self.objective(weights)
        self.problem = (
            [pairs[x] for x in self.kept],
            objective,
            [self.positions[x] for x in hints if x in self.positions],
            self._rows(rows, self.positions),
        )

    def objective(self, weights: list) -> tuple[list, int]:
        """Substitute the same constants and complements into another objective."""
        offset = sum(weights[x] for x in self.fixed) + sum(
            weights[x] for x in self.opposite
        )
        objective = [weights[x] for x in self.kept]
        for x, y in self.opposite.items():
            objective[self.positions[y]] -= weights[x]
        return objective, offset

    def _rows(self, rows: list, positions: dict) -> list:
        """Substitute constants and complements in both sides of every interval."""
        reduced = []
        for ids, coeff, lo, hi in rows:
            shift = 0
            terms = defaultdict(int)
            for x, c in zip(ids, coeff, strict=True):
                if x in self.fixed:
                    shift += c
                elif x in self.opposite:
                    shift += c
                    terms[positions[self.opposite[x]]] -= c
                else:
                    terms[positions[x]] += c
            terms = {x: c for x, c in terms.items() if c}
            if terms:
                reduced.append(
                    (list(terms), list(terms.values()), lo - shift, hi - shift)
                )
            else:
                require(lo <= shift <= hi, "inconsistent constant repair row")
        return reduced

    def restore(self, bits: list) -> list:
        """Reconstruct all selected literals in original assignment order."""
        chosen = self.fixed.union(self.kept[x] for x in bits)
        chosen.update(x for x, y in self.opposite.items() if y not in chosen)
        return sorted(chosen)
