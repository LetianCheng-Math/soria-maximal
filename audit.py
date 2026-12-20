"""Independent regression tests for Sections 5 and 6. No external packages."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import floor


def cutoff_example():
    # Rows are a, columns are b. The path exchanges ab for ba.
    bits = tuple(product((0, 1), repeat=2))
    f = {x: 3 * int(x == (1, 1)) for x in bits}
    grand = Q(sum(f.values()), 4)
    row = {x: Q(sum(f[x[0], b] for b in (0, 1)), 2) for x in bits}
    col = {x: Q(sum(f[a, x[1]] for a in (0, 1)), 2) for x in bits}
    delta = {x: f[x] - row[x] - col[x] + grand for x in bits}
    z = {x: delta[x] * (grand <= 1) for x in bits}
    assert (grand, row[0, 1], f[0, 1], col[0, 1]) == (Q(3, 4), 0, 0, Q(3, 2))
    assert grand + (f[0, 1] - row[0, 1]) - z[0, 1] == col[0, 1]
    for i in (0, 1):
        assert z[0, i] + z[1, i] == z[i, 0] + z[i, 1] == 0

    # Two incorrect extensions and the exact values witnessing their failure.
    bad = {x: delta[x] * (max(grand, row[x], f[x]) <= 1) for x in bits}
    assert (bad[0, 0] + bad[1, 0]) / 2 == Q(3, 8)
    x = (1, 1)
    after = grand + (row[x] - grand) + (f[x] - row[x]) * (row[x] <= 1)
    assert after == Q(3, 2) and f[x] == 3
    # Orthogonality must not be used between different groups.
    d_b = {x: (f[x] - row[x]) * (row[x] <= 1) for x in bits}
    assert all(v == 0 for v in d_b.values())
    # Rescale to avoid this cutoff. D_b and Z_ab now have nonzero inner product.
    d_b = {x: (f[x] - row[x]) / 2 for x in bits}
    assert sum(d_b[x] * (z[x] / 2) for x in bits) / 4 == Q(9, 64)


def rounded(length):
    u = Q(1)
    while u < 4 * length:
        u *= 2
    while u >= 8 * length:
        u /= 2
    return u


def origin(k, j):
    return Q(2)**k * (1 if k % 2 == 0 else -1) * Q(j, 3)


def grid_checks():
    cases = 0
    for k in range(-6, 7):
        u = Q(2)**k
        for j in range(3):
            for m in range(-4, 5):
                coarse = origin(k+1, j) + m * 2*u
                assert ((coarse-origin(k, j))/u).denominator == 1

        # Left and right endpoints can coincide with grid endpoints.
        for m in range(-96, 97):
            for n in range(6, 13):
                a = u * Q(n, 48)
                assert rounded(a) == (u / 2 if n == 6 else u)
                if n == 6:
                    continue
                x = u * Q(m, 48)
                good = 0
                for j in range(3):
                    left = origin(k, j)
                    left += u * floor((x-left)/u)
                    good += int(left < x and x+a < left+u)
                assert good >= 2
                cases += 1
    return cases


def variations(u, v):
    signs = [a > b for a, b in zip(u, v, strict=True) if a != b]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def order_checks():
    # Include ties, strict comparisons collapsed by rounding, and mixed scales.
    values = [Q(1, 16), Q(5, 64), Q(1, 8), Q(3, 4), Q(1), Q(9, 8)]
    vectors = list(product(values, repeat=4))
    depths = {v: tuple(1/rounded(t) for t in v) for v in vectors}
    count = 0
    for a, b in combinations(vectors, 2):
        if variations(a, b) <= 1:
            assert variations(depths[a], depths[b]) <= 1
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cutoff_example()
    print("First crossing and three negative controls passed")
    print("Interval tests", grid_checks())
    print("Ordered pairs of shapes checked up to reversal", order_checks())
