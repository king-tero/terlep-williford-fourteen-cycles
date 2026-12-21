"""Check the exceptional closed walks as identities over the integers."""

import sympy as s
from common import require, side


def point(line, x):
    m, l, M, N, O, K, G, H = line
    y = x * m - l
    a, b, c = x * l - M, x * M - N, x * N - O
    d = y * M - 2 * a * l + b * m - K
    e = x * K + y * N - 3 * b * l + 2 * c * m - G
    f = 2 * y * K - 3 * d * l + e * m - H
    return tuple(map(s.expand, (x, y, a, b, c, d, e, f)))


def line(p, m):
    x, y, a, b, c, d, e, f = p
    l = x * m - y
    M, N, O = x * l - a, x * (x * l - a) - b, x * (x * (x * l - a) - b) - c
    K = y * M - 2 * a * l + b * m - d
    G = x * K + y * N - 3 * b * l + 2 * c * m - e
    H = 2 * y * K - 3 * d * l + e * m - f
    return tuple(map(s.expand, (m, l, M, N, O, K, G, H)))


def same(actual, expected, name):
    require(len(actual) == len(expected) and all(s.expand(a - b) == 0 for a, b in zip(actual, expected)), name)


def psi(p):
    x, y, a, b, c, d, e, f = p
    return s.Matrix(
        [
            a,
            x * a + b,
            x * x * a + x * b + c,
            2 * a * y + d,
            4 * a * x * y + 2 * b * y + d * x + e,
            6 * a * y * y + 3 * d * y + f,
        ]
    )


def check_sides():
    x, y, u, v, a, b, m = s.symbols("x y u v a b m")
    l = s.symbols("L0:8")
    p, q = point(l, x), point(l, u)
    change = s.diag(1, 1, 1, 2, 2, 6) * s.Matrix(side(x, p[1], u, q[1]))
    same(psi(q) - psi(p), change, "integer endpoint identity")
    z = s.symbols("z0:6")
    require(psi((x, y) + z).jacobian(z).det() == 1, "triangular coordinate change")

    def transformed(X, Y, U, V):
        return s.Matrix(side(X + a, Y + b + m * X, U + a, V + b + m * U))

    order = [0, 1, 3, 2, 4, 5]
    scale = s.diag(1, 1, 2, 1, 2, 6)
    displayed = s.Matrix([
        [1, 0, 0, 0, 0, 0],
        [3*a, 1, 0, 0, 0, 0],
        [6*b, 2*m, 1, 0, 0, 0],
        [6*a**2, 4*a, 0, 1, 0, 0],
        [24*a*b, 8*(b+a*m), 4*a, 4*m, 1, 0],
        [36*b**2, 24*b*m, 12*b, 6*m**2, 3*m, 1]
    ])

    # Evaluating at the origin gives the endpoint correction.
    mixed = transformed(x, y, u, v) - transformed(0, 0, u, v) + transformed(0, 0, x, y)
    basis = (x * v, x * x * v, x**3 * v, x * v * v, x * x * v * v, x * v**3)

    def row(expr):
        polynomial = s.Poly(expr, x, y, u, v)
        return [polynomial.coeff_monomial(term) for term in basis]

    M = s.Matrix([row(expr) for expr in mixed])
    same(mixed, M * s.Matrix(side(x, y, u, v)), "affine identity on a single directed side")
    require(M.is_lower and list(M.diagonal()) == [1] * 6, "unipotent affine action")
    for entry in M:
        s.Poly(entry, a, b, m, domain=s.ZZ)
    same(scale * M.extract(order, order), displayed * scale, "scaled matrix of Section 7.4")
    require(displayed.det() == 1, "unit determinant")
    for p, active in [(2, {0, 1, 3}), (3, {0, 1, 2, 3, 4})]:
        for i in active:
            for j in set(range(6)) - active:
                require(s.Poly(displayed[i, j], a, b, m, modulus=p).is_zero, "inactive input")
    print("Endpoint correction, displayed shear matrix and active subsystems: PASS")


check_sides()
# Generic inverse maps and the line-update identities hold over the integers.
raw_point = s.symbols("p1:9")
raw_line = s.symbols("l1:9")
x, m, b = s.symbols("x m b")
same(point(line(raw_point, m), raw_point[0]), raw_point, "generic point inverse")
same(line(point(raw_line, x), raw_line[0]), raw_line, "generic line inverse")
old_point = point(raw_line, x)
updated = line(old_point, raw_line[0] + b)
same(
    [updated[i] - raw_line[i] for i in range(5)],
    [b, b * x, b * x * x, b * x**3, b * x**4],
    "first five line increments",
)
same(
    [updated[5] - raw_line[5]],
    [b * (x**3 * raw_line[0] - 3 * x * x * raw_line[1] + 3 * x * raw_line[2] - raw_line[3])],
    "sixth line increment",
)
for expr in (
    updated[6] - raw_line[6],
    updated[7] - raw_line[7] - b * raw_line[6],
    updated[5] - raw_line[5] - b * (x * (raw_line[0] + raw_line[1] + raw_line[2]) + raw_line[3]),
):
    rem = s.Poly(expr, *raw_line, x, b, modulus=2).rem(s.Poly(x**2 - x, *raw_line, x, b, modulus=2))
    require(rem.is_zero, "binary line increments")
x, y, a, b = s.symbols("x y a b")
current = (0,) * 8
for xx, bb in zip([x, y, x, y], [a, b, -a, -b]):
    current = line(point(current, xx), current[0] + bb)
same(current[:5], (0,) * 5, "four-step Vandermonde closure")
same([current[5]], [2 * a * b * (y - x) ** 3], "four-step obstruction")
print("Generic incidence inverses, line increments, and four-step obstruction: PASS")

t = s.Symbol("t")
a = (t - 1) ** 2
c = t * t * (t - 1)
D = t * t * (t - 1) ** 3
rows = [
    (0, 0, 0),
    (1, 2, (t - 1) ** 2),
    (t + 1, 2 * (t + 1), -(t - 1) * (t**3 - 2 * t * t + t + 1)),
    (t, 2 * t, -(t**4 - 5 * t**3 + 5 * t * t - 4 * t + 1)),
    (-(t - 1), -2 * (t - 1) * (t + 1), 3 * t**3 + t * t - 2 * t + 1),
    (0, 0, 3 * t**3),
    (0, 0, 3 * t**3),
]
current = (0,) * 8
for i, (x, b) in enumerate(zip([0, 1, 0, t, 0, 1, t], [a, c, -t * a, 1, (t - 1) ** 3, -c, -1])):
    p = point(current, x)
    same(line(p, current[0]), current, "point-to-line inverse")
    current = line(p, current[0] + b)
    same(
        current[5:],
        (D * rows[i][0], D * rows[i][1], 2 * D * rows[i][2]),
        "exceptional table row " + str(i + 1),
    )
    if i == 5:
        same(current, (1, t, t * t, t**3, t**4, 0, 0, 6 * t**5 * (t - 1) ** 3), "penultimate line")
same(current, (0,) * 7 + (6 * t**5 * (t - 1) ** 3,), "final exceptional line")
for steps, expected in [(4, (4, 2, 2, 2, 2, 2, 4, 4)), (6, (6, 3, 3, 3, 3, 3, 6, 6))]:
    current = (0,) * 8
    for i in range(steps):
        current = line(point(current, i % 2), current[0] + 1)
    same(current, expected, "alternating walk")
print(
    "Exceptional integer identities: 21 table entries, both terminal lines, and alternating walks PASS"
)
