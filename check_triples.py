"""Independent check and constructive solver for the 13-type result.

Python 3.10+, standard library only. Run without arguments for the checks.
To obtain an allocation, call allocate(rows), where a row is (triple, r, b).
Item identifiers and the two population counts are nonnegative integers.
"""
from collections import Counter
from itertools import combinations, permutations, product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def designs():
    # Build X and Y from their structural descriptions, independently of Lean.
    v = range(9)
    x = [tuple(range(3*i, 3*i+3)) for i in range(3)]
    x += [tuple(t for t in v if (t % 3 - a*(t//3)) % 3 == b)
          for a, b in product(range(3), repeat=2)]
    y = [tuple(j for j in range(3) if j != i//2) + (i+3,) for i in range(6)]
    y += [(i, 3+2*i, 4+2*i) for i in range(3)]
    y += [(a+3, b+5, c+7) for a, b, c in product(range(2), repeat=3)
          if (a+b+c) % 2 == 0]
    return x, x+[(0, 1, 3)], y


def exact_covers(double):
    # All labelled simple systems on 9 points with a specified pair multiplicity.
    pairs = list(combinations(range(9), 2))
    edges = list(combinations(range(9), 3))
    blocks = [tuple(pairs.index(p) for p in combinations(t, 2)) for t in edges]
    through = [[j for j, b in enumerate(blocks) if i in b] for i in range(36)]
    demand = [1 + int(set(p) <= double) for p in pairs]
    chosen, answers = set(), set()

    def visit():
        i = next((i for i, d in enumerate(demand) if d), None)
        if i is None:
            answers.add(frozenset(edges[j] for j in chosen))
            return
        for j in through[i]:
            b = blocks[j]
            if j in chosen or any(demand[k] == 0 for k in b):
                continue
            for k in b:
                demand[k] -= 1
            chosen.add(j)
            visit()
            chosen.remove(j)
            for k in b:
                demand[k] += 1

    visit()
    return answers


def image(h, p):
    return frozenset(tuple(sorted(p[i] for i in t)) for t in h)


def verify_classification():
    plane, x, y = designs()
    simple = exact_covers(set())
    extra = exact_covers({0, 1, 2})
    # Normalize the repeated triangle of X from 013 to 012; Y already has 012.
    x = image(x, (0, 1, 3, 2, 4, 5, 6, 7, 8))
    xs, ys = set(), set()
    for tail in permutations(range(3, 9)):
        p = (0, 1, 2) + tail
        xs.add(image(x, p))
        ys.add(image(y, p))
    check(xs.isdisjoint(ys) and extra == xs | ys, "13-edge classification")
    # A 12-edge cover has a unique line through 0,1; choose its third point.
    planes = set()
    for t in range(2, 9):
        for rest in permutations(i for i in range(2, 9) if i != t):
            planes.add(image(plane, (0, 1, t) + rest))
    check(simple == planes, "12-edge classification")
    print(f"9 items, 12 triples: {len(simple)} labelled systems")
    print(f"9 items, 13 triples, fixed excess triangle: {len(xs)} X + {len(ys)} Y")


def verify_splits():
    # The 14 affine planes: nonzero binary normal and either offset.
    planes = [{i for i in range(8) if (i & a).bit_count() % 2 == b}
              for a in range(1, 8) for b in range(2)]
    for t in combinations(range(8), 3):
        check(sum(set(t) <= s for s in planes) == 1, "affine containment")
        check(sum(set(t).isdisjoint(s) for s in planes) == 1, "affine avoidance")
    print("8 items: both orientations checked for all 56 triples")
    _, x, y = designs()
    certificates = [
        (x, (0,1,2), 4, [(3,6),(5,9),(7,10),(8,11)],
         ['1257','1346','0247','0158','3568','0268','0235','0128','2345','3678']),
        (y, (6,7,8), 9, [(0,1),(2,3),(4,12),(5,10)],
         ['0678','1478','2358','2457','1268','0248','0146','0348','1456','2678'])]
    for h, abc, d, pairs, splits in certificates:
        check(len(set(abc + (d,) + sum(pairs, ()))) == 12, "overlap")
        expected = [((), pair) for pair in pairs + [(i,d) for i in abc]]
        expected += [((i,), (j,)) for i, j in zip(abc, abc[1:]+abc[:1])]
        for s, want in zip(splits, expected, strict=True):
            a = set(map(int, s))
            result = tuple(tuple(i for i, t in enumerate(h) if set(t) <= side)
                           for side in (a, set(range(9))-a))
            check(result == want, f"wrong split {s}")
    print("9 items: all 20 splits checked")


def allocate(rows):
    """Return the two bundles of named items and the two unsatisfied counts."""
    weights = {}
    for t, r, b in rows:
        t = frozenset(t)
        if (len(t) != 3 or any(type(v) is not int or v < 0 for v in (*t,r,b))):
            raise ValueError("Expected three distinct item IDs and two counts.")
        if r+b:
            a, c = weights.get(t, (0,0))
            weights[t] = (a+r, c+b)
    if len(weights) > 13:
        raise ValueError("Outside the 13-type theorem")
    all_items = set().union(*weights)
    blocks = [{x} for x in sorted(all_items)]
    while len(blocks) > 8:
        pair = next(((i,j) for i,j in combinations(range(len(blocks)),2)
                     if not any(t & blocks[i] and t & blocks[j] for t in weights)), None)
        if pair is None:
            break
        i,j = pair
        blocks[i].update(blocks.pop(j))
    check(len(blocks) <= 9, "pair bound")
    nr = sum(r for r,b in weights.values())
    nb = sum(b for r,b in weights.values())
    for bits in product((0,1), repeat=len(blocks)):
        p = set().union(*(s for bit,s in zip(bits,blocks) if bit))
        q = all_items - p
        lost_r = sum(r for t,(r,b) in weights.items() if t <= q)
        lost_b = sum(b for t,(r,b) in weights.items() if t <= p)
        if 7*lost_r <= nr and 7*lost_b <= nb:
            return sorted(p), sorted(q), lost_r, lost_b
    raise AssertionError("counterexample")


if __name__ == "__main__":
    verify_classification()
    verify_splits()
    fano = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
    check(all(any(set(t) <= a or set(t).isdisjoint(a) for t in fano)
              for k in range(8) for a in map(set, combinations(range(7),k))), "Fano")
    check(max(allocate([(t,1,1) for t in fano])[2:]) == 1, "tight example")
    for h in designs() + ([(3*i,3*i+1,3*i+2) for i in range(13)],):
        allocate([(t,i+1,15-i) for i,t in enumerate(h)])
    print("Fano sharpness and sample allocations passed")
