"""Exact algebraic checks for the Terlep–Williford incidence graph."""

from common import require
import sys
from itertools import product
import json


def invs(X, Y, q):
    out = [0] * 6
    for i in range(7):
        x, y = (X[i], Y[i])
        u, v = (X[(i + 1) % 7], Y[(i + 1) % 7])
        w = x * v - u * y
        terms = [
            1,
            x + u,
            x * x + x * u + u * u,
            y + v,
            2 * x * y + x * v + u * y + 2 * u * v,
            y * y + y * v + v * v,
        ]
        out = [(a + w * b) % q for a, b in zip(out, terms)]
    return out


def solve(M, b, q):
    a = [r[:] + [v] for r, v in zip(M, b)]
    for i in range(3):
        j = next((j for j in range(i, 3) if a[j][i] % q))
        a[i], a[j] = (a[j], a[i])
        k = pow(a[i][i], -1, q)
        a[i] = [v * k % q for v in a[i]]
        for j in range(3):
            if j != i:
                t = a[j][i]
                a[j] = [(v - t * w) % q for v, w in zip(a[j], a[i])]
    return [a[i][3] for i in range(3)]


rows = []
for q in [5, 7, 11]:
    count = gzero = 0
    for u, z, d, v in product(range(q), repeat=4):
        if d * v * z * (u - d) * (u - v) * (z - v) * (u - 1) * (v - 1) * (z - 1) * (d - 1) % q == 0:
            continue
        X = [0, 1, 0, u, z, d, v]
        Y = [0, 0, 1, 0, 0, 0, 0]
        rhs = invs(X, Y, q)
        cols = []
        for i in [3, 4, 5]:
            w = Y[:]
            w[i] = 1
            val = invs(X, w, q)
            cols.append([(val[j] - rhs[j]) % q for j in range(3)])
        M = [[cols[j][i] for j in range(3)] for i in range(3)]
        r, s, t = solve(M, [-x % q for x in rhs[:3]], q)
        Y = [0, 0, 1, r, s, t, 0]
        E0 = invs(X, Y, q)[3]
        h = -E0 % q
        Y[1] = h
        if not h or (1 - u - r + u * h) % q == 0:
            continue
        val = invs(X, Y, q)
        require(
            val[0] == val[1] == val[2] == val[3] == 0,
            "Identity failed: val[0] == val[1] == val[2] == val[3] == 0",
        )
        count += 1
        if val[4] == 0:
            gzero += 1
            require(val[5] != 0, "Identity failed: val[5] != 0")
    rows.append(
        {
            "q": q,
            "charts_with_ABC_E_zero_and_two_required_corners_nondegenerate": count,
            "also_G_zero": gzero,
            "also_H_zero": 0,
        }
    )
print(json.dumps(rows, indent=2))
