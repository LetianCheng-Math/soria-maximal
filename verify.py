"""Finite, exact checks for Sections 2, 4 and 5. Run with Python 3.10+."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def ordered(a, b):
    signs = [x > y for x, y in zip(a, b) if x != y]
    return sum(i != j for i, j in zip(signs, signs[1:])) <= 1


def depth_mask(lengths, target):
    shift = mask = 0
    for length, depth in zip(lengths, target, strict=True):
        assert 0 <= depth <= length
        mask |= ((1 << depth) - 1) << shift
        shift += length
    return mask


def sweep(lengths, targets):
    """Record every prefix once at initialization and each newly created one."""
    axis = [i for i, n in enumerate(lengths) for _ in range(n)]
    group = {1 << j: i for j, i in enumerate(axis)}
    word = list(group)
    initial = [0] + [2**i - 1 for i in range(1, len(word) + 1)]
    swaps = {}
    seen = set(initial)
    # Integers in increasing order compare by their largest differing bit.
    for target in sorted(depth_mask(lengths, k) for k in targets):
        before = word.copy()
        left = 0
        for j in range(len(word)):
            if not (word[j] & target):
                continue
            for h in range(j, left, -1):
                a, b = word[h - 1:h + 1]
                assert a < b and group[a] < group[b] and (a, b) not in swaps
                s = sum(word[:h - 1])
                assert {s, s | a, s | a | b} <= seen
                swaps[a, b] = s
                word[h - 1], word[h] = b, a
                seen.add(s | b)
            left += 1
        assert word == sorted(before, key=lambda bit: not (bit & target))
        assert sum(word[:left]) == target and target in seen
    return initial, swaps, group


def admissible_families(pool, prefix=()):
    yield prefix
    for j, k in enumerate(pool):
        rest = [l for l in pool[j + 1:] if ordered(k, l)]
        yield from admissible_families(rest, prefix + (k,))


def all_sweeps(lengths):
    pool = list(product(*(range(n + 1) for n in lengths)))
    count = 0
    for family in admissible_families(pool):
        sweep(lengths, family)
        count += 1
    return count


def test_cube(lengths, targets, values, level, counts):
    """Scale all conditional means by the cube size to keep integer arithmetic."""
    size = 1 << sum(lengths)
    assert len(values) == size and min(values) >= 0 and level > 0
    assert all(ordered(a, b) for a, b in combinations(targets, 2))
    initial, swaps, group = sweep(lengths, targets)
    points = range(size)
    cutoff = level * size

    @cache
    def mean(s):
        totals = Counter()
        for x in points:
            totals[x & s] += values[x]
        return [totals[x & s] << s.bit_count() for x in points]

    raw, clipped = {}, {}
    for t in initial[1:]:
        a = (t + 1) // 2
        parent = mean(t ^ a)
        raw[a] = [u - v for u, v in zip(mean(t), parent)]
        clipped[a] = [raw[a][x] if parent[x] <= cutoff else 0 for x in points]
    delta, z = {}, {}
    for (a, b), s in swaps.items():
        table = [mean(t) for t in (s, s | a, s | b, s | a | b)]
        delta[a, b] = [u - v - w + y for u, v, w, y in zip(*table)]
        z[a, b] = [delta[a, b][x] if mean(s)[x] <= cutoff else 0 for x in points]

    # Centering and independence of later digits, with all other digits fixed.
    for terms in (clipped, z):
        pairs = {k: k if isinstance(k, tuple) else (k,) for k in terms}
        for k, digits in pairs.items():
            v = terms[k]
            for a in digits:
                assert all(v[x] == -v[x ^ a] for x in points)
                for b in group:
                    if b > a and group[b] == group[a]:
                        assert all(v[x] == v[x ^ b] for x in points)
        axes = {k: tuple(group[b] for b in digits) for k, digits in pairs.items()}
        for k, l in combinations(terms, 2):
            if axes[k] == axes[l]:
                assert sum(t * u for t, u in zip(terms[k], terms[l])) == 0
                counts["inner products"] += 1

    # The two projections in Section 6. Each conditional sum must divide exactly.
    def project(v, mask):
        buckets = Counter()
        for x, value in enumerate(v):
            buckets[x & ~mask] += value
        m = 1 << mask.bit_count()
        assert all(t % m == 0 for t in buckets.values())
        return [buckets[x & ~mask] // m for x in points]

    for i, j in combinations(range(len(lengths)), 2):
        left = [a for a in group if group[a] == i]
        right = [b for b in group if group[b] == j]
        terms = {(a, b): v for (a, b), v in z.items() if a in left and b in right}
        total = [sum(v[x] for v in terms.values()) for x in points]
        for q in range(len(right) + 1):
            part = project(total, sum(right[q:]))
            for p in range(len(left) + 1):
                both = project(part, sum(left[p:]))
                direct = [v for (a, b), v in terms.items() if a in left[p:] and b in right[:q]]
                for x in points:
                    assert part[x] - both[x] == sum(v[x] for v in direct)
                counts["projection identities"] += 1

    # Independently compare the two sides of (8), and (9) through first crossing.
    crossed = set()
    for step, t in enumerate(initial + [s | b for (a, b), s in swaps.items()]):
        inv = [(a, b) for a in group for b in group if a < b and not a & t and b & t]
        old = list(bits(t))
        for x, actual in enumerate(mean(t)):
            root = mean(0)[x]
            full = root + sum(raw[a][x] for a in old) - sum(delta[k][x] for k in inv)
            cut = root + sum(clipped[a][x] for a in old) - sum(z[k][x] for k in inv)
            assert full == actual
            counts["prefix evaluations"] += 1
            if x not in crossed:
                assert cut == actual
                if actual > cutoff:
                    key = "later" if step >= len(initial) else "initial"
                    counts[key + " first crossings"] += 1
                    crossed.add(x)
            elif cut != actual:
                counts["post-crossing mismatches"] += 1
    counts["cubes"] += 1
    mean.cache_clear()


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert not ordered((1, 0, 1), (0, 1, 0))
    for lengths in ((1, 1, 1, 1), (2, 1, 2)):
        print(lengths, all_sweeps(lengths), "admissible families, including the empty set")

    counts = Counter()
    # Exhaust every 2 by 2 table with entries in {0,1,2,3,4}, including ties.
    for table in product(range(5), repeat=4):
        test_cube((1, 1), [(0, 1), (1, 0)], table, 1, counts)
    assert counts["later first crossings"] and counts["post-crossing mismatches"]

    rng = Random(1986)
    for n in (2, 3):
        targets = [(a, (a + b) // 2, (a + 2*b) // 3, b)
                   for a, b in product(range(n + 1), repeat=2)]
        size = 1 << (4 * n)
        for _ in range(4):
            values = [rng.choice((0, 0, 0, 1)) for _ in range(size)]
            for x in rng.sample(range(size), size // 64):
                values[x] = rng.randrange(10, 64)
            test_cube((n,) * 4, targets, values, 1, counts)
    assert counts["inner products"]
    for label, n in sorted(counts.items()):
        print(f"{label:30s} {n:8d}")
    print("OK. Post-crossing mismatches are expected outside the scope of (9).")


if __name__ == "__main__":
    main()
