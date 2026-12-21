"""Compute the group of displacements by eliminating all fundamental cycles."""
from itertools import product

from common import require
from finite_geometry import Field, moments


def verify(q):
    f = Field(q)
    p = f.p
    degree, size = 1, p
    while size < q:
        degree += 1
        size *= p
    require(size == q, "invalid field order")

    # A spanning tree of the complete multipartite plane graph. A point
    # with zero abscissa is reached via (1, 0).
    paths = {(x, y): [(0, 0)] + ([(1, 0)] if x == 0 else []) + [(x, y)]
             for x, y in product(range(q), repeat=2)}
    paths[0, 0] = [(0, 0)]
    basis = {}
    for point, left in paths.items():
        for other, right in paths.items():
            if point[0] >= other[0]:
                continue
            xs, ys = zip(*(left + right[:0:-1]))
            changes = moments(xs, ys, f)
            shifts = [f.mul[k % p][v] for v, k in zip(changes, (1, 1, 1, 2, 2, 6))]
            row = [v // p**j % p for v in shifts for j in range(degree)]
            for i, value in enumerate(row):
                if not value:
                    continue
                if i not in basis:
                    inverse = pow(value, -1, p)
                    basis[i] = [a * inverse % p for a in row]
                    break
                row[:] = [(a - value * b) % p for a, b in zip(row, basis[i])]
    count = p ** (6 * degree - len(basis))
    inactive = sum(k % p == 0 for k in (2, 2, 6))
    require(count == q ** (inactive + max(0, 5 - q)), f"component count over F_{q}")
    print(f"q={q}  rank over F_{p}={len(basis)}  components={count}")


if __name__ == "__main__":
    for order in (2, 3, 4, 5, 7, 8, 9, 16):
        verify(order)
