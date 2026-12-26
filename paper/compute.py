"""Check all multiplicity profiles and the thirteen matching example."""

# Standard Library
from collections import defaultdict
from itertools import product

# First Party
from ouropen_emit import Emitter


def subsets(items):
    for bits in product((0, 1), repeat=len(items)):
        yield {x for x, bit in zip(items, bits) if bit}


def profiles(out):
    cases = 0
    printed = {
        (1, 1, 1, 1, 1): [0, 0, 3, 4, 0, 0, 0, 2, 2],
        (2, 1, 1, 1): [1, 4, 4, 4, 0, 1, 3, 3, 2],
        (2, 2, 1): [2, 4, 4, 0, 0, 2, 1, 3, 1],
    }
    for weights, row in printed.items():
        maxima = [-1] * len(row)
        cost = (0, 0, 1, 2, 4) if 2 in weights else (0, 0, 0, 1, 3)
        indices = set(range(len(weights)))
        for chosen in subsets(indices):
            d = sum(weights[i] for i in chosen)
            if d == 5:
                continue
            for removed in subsets(chosen):
                w = sum(weights[i] for i in removed)
                gain = sum(cost[d] - cost[d - weights[i]] for i in removed)
                if gain < 3 * max(0, w - 2):
                    raise ValueError((weights, chosen, removed))
                cases += 1
            for u in [None, *sorted(chosen)]:
                base = d if u is None else d - weights[u]
                added = sum(cost[base + weights[i]] - cost[base]
                            for i in indices - chosen
                            if base + weights[i] <= 4)
                column = d if u is None else d + 4
                maxima[column] = max(maxima[column], added)
                if added > (4 if u is None else 3):
                    raise ValueError((weights, chosen, u))
                cases += 1
        if maxima != row:
            raise ValueError((weights, maxima, row))
    out.check('nonempty', cases > 0)
    out.emit('cases', cases, note='Local deletion and addition tests')


def matchings():
    for c in range(4):
        yield [(6 + i, 10 + (i + c) % 4) for i in range(4)]
    for c in range(2):
        yield [(i, (i + c) % 10) for i in range(10)]
    domain = [*range(6), *range(10, 18)]
    for c in range(2, 7):
        yield [(x, (i + c) % 14) for i, x in enumerate(domain)]
    yield list(zip([6, 7, *range(10, 18)], [8, 9, *range(8)]))
    yield list(zip(range(8, 18), [7, 8, 1, 2, 3, 4, 5, 6, 9, 0]))


def main():
    out = Emitter()
    profiles(out)
    left, right = defaultdict(set), defaultdict(set)
    edges = set()
    for c, pairs in enumerate(matchings()):
        for x, y in pairs:
            if c in left[x] or c in right[y] or (x, y) in edges:
                raise ValueError((c, x, y))
            left[x].add(c)
            right[y].add(c)
            edges.add((x, y))
    out.check('left', len(left) == 18 and all(
        len(row) == 7 for row in left.values()))
    out.check('right', len(right) == 14 and all(
        len(row) == 9 for row in right.values()))
    reached = {0}
    while True:
        neighbors = {y for x, y in edges if x in reached}
        more = {x for x, y in edges if y in neighbors}
        if more == reached:
            break
        reached = more
    out.check('connected', reached == set(left) and neighbors == set(right))
    sets = {frozenset(row) for row in [*left.values(), *right.values()]}
    out.check('six', len(sets) == 6)
    out.emit('edges', len(edges), note='Simple edges in the example')
    out.emit('palettes', len(sets), note='Distinct incident color sets')
    out.save()


if __name__ == '__main__':
    main()
