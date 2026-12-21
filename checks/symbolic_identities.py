"""Exact algebraic checks for the Terlep–Williford incidence graph."""

from common import invariants, require
import itertools
import sympy as sp

words = set(itertools.permutations((0, 0, 0, 1, 1, 2, 2)))
words = {w for w in words if all((w[i] != w[(i + 1) % 7] for i in range(7)))}


def orbit(w):
    out = set()
    for reverse in (False, True):
        v = w[::-1] if reverse else w
        for j in range(7):
            u = v[j:] + v[:j]
            out.add(u)
            out.add(tuple((3 - x if x else 0 for x in u)))
    return out


reps = []
while words:
    w = min(words)
    reps.append(w)
    words -= orbit(w)
print("word_orbits", reps)
require(len(reps) == 2, "Identity failed: len(reps) == 2")
for ref in ((0, 1, 0, 1, 2, 0, 2), (0, 1, 0, 2, 0, 1, 2)):
    require(
        any((ref in orbit(x) for x in reps)),
        "Identity failed: any((ref in orbit(x) for x in reps))",
    )
print("supplied_word_types_cover_both_orbits")
z, a, b, c, f = sp.symbols("z a b c f")

I = invariants([0, 1, 0, 1, z, 0, z], [0, a, -c, a + b, (a + b) * z, -f * z, 0])
require(
    sp.expand(I[4] - 2 * z * I[3] + 2 * b * c * (z - 1)) == 0,
    "Identity failed: sp.expand(I[4] - 2 * z * I[3] + 2 * b * c * (z - 1)) == 0",
)
II = invariants(
    [0, 1, 0, z, 0, 1, z], [0, a, -c, (a + b) * z + c * (z - 1), -c - f * z, f * (1 - z), 0]
)
require(
    sp.expand(II[4] - 2 * z * II[3] - 2 * c * (z - 1) * (a - f * (z - 1) ** 2)) == 0,
    "Identity failed: sp.expand(II[4] - 2 * z * II[3] - 2 * c * (z - 1) * (a - f * (z - 1) ** 2)) == 0",
)
combination = II[5] - (b * z + c * z - 2 * c + f * z**3 - 2 * f * z**2) * II[3]
require(
    sp.expand(combination.subs(a, f * (z - 1) ** 2) - b * c * f * z**2) == 0,
    "nonzero H obstruction",
)
print("zero_pole_eliminations PASS")
u, z, d, v, h, r, s, t, R, SS, T = sp.symbols("u z d v h r s t R SS T")
X = [0, 1, 0, u, z, d, v]
Y = [0, h, 1, r, s, t, 0]
A, B, C, E, G, H = invariants(X, Y)
L = u - v
P = z - v
D = u - d
K = d + z - 1
ga = -(d - 1) * (z - 1) / v
rsol = (u - 1) * (ga - K) / (d * z)
tsol = (u - 1) * ga / (L * P)
ssol = (u - 1) * (1 + z * rsol / (u - 1) - P * tsol / (u - 1)) / D


def check(name, e):
    residual = sp.factor(sp.together(e))
    if residual != 0:
        raise ArithmeticError((name, residual))
    print(name, "OK", flush=True)


check(
    "linear_det",
    sp.det(sp.Matrix([[sp.diff(F, w) for w in [r, s, t]] for F in [A, B, C]]))
    - d * v * z * D * L * P,
)
for name, F in [("A", A), ("B", B), ("C", C)]:
    check(name, F.subs({r: rsol, s: ssol, t: tsol}))
J = (G - 2 * E).subs({r: (u - 1) * R, s: (u - 1) * SS, t: (u - 1) * T}) / (2 * (u - 1) ** 2)
f = lambda x: x * (x - 1)
note2J = (
    -1
    - 2 * u * R
    - z * (2 * u + z - 2) * R**2
    + D * (u + d + 2 * z - 2) * SS**2
    + P * (z + v + 2 * d - 2) * T**2
    + 2 * (f(u) - f(z)) * R * SS
    + 2 * (f(z) - f(d)) * SS * T
)
check("2J", 2 * J - note2J)
cc = 1 + z * R
actual = sp.Poly(sp.cancel((D * J).subs(SS, (cc - P * T) / D)), T)
expected_coefficients = [
    K * (1 + R) + ga * R * (u + z - 1),
    -P * (u + z - 1) * (1 + u * R) + (v - d) * K * cc,
    L * P * K,
]
for k, N in enumerate(expected_coefficients):
    check("DJ_coeff_" + str(k), (actual.coeff_monomial(T**k) - N).subs(R, (ga - K) / (d * z)))
formula = K * L * (1 + R) - ga * (u + z - 1) * (1 + v * R) + ga * K / P * ((v - d) * cc + ga)
check(
    "LDJ_after_LPT",
    (L * (D * J).subs(SS, (cc - P * T) / D).subs(T, ga / (L * P)) - formula).subs(
        R, (ga - K) / (d * z)
    ),
)
for name, e in [
    ("rel1", d * z * (1 + R) - ga * (1 - v)),
    ("rel2", d * z * (1 + v * R) - K * (1 - v)),
    ("rel3", (v - d) * cc + ga - (v - 1) * (1 - z) / d),
]:
    check(name, e.subs(R, (ga - K) / (d * z)))
check(
    "identity6",
    (D * L * (G - 2 * E) / (2 * (u - 1) ** 2)).subs({r: rsol, s: ssol, t: tsol})
    + ga * v * (v - 1) ** 2 * K / (d * z * P),
)
rs = (1 - u) / v
js = sp.factor((tsol / rs).subs(d, 1 - z))
is_ = sp.factor((ssol / rs).subs(d, 1 - z))
Ns = sp.factor((1 - js) / (u - (1 - z)))
check("i_PN", is_ - (z - v) * Ns)
check("LPj", L * (z - v) * js - z * (1 - z))
check("i+j", is_ + js - 1 - (1 - u - v) * Ns)
e = -z + (z - v) * js**2 + is_ * (L + (v - (1 - z)) * js)
g = -z + (z - v) * js**3 + is_**2 * (L + (v - (1 - z)) * js) + is_ * (u - z + (z - (1 - z)) * js**2)
for name, F, note in [
    ("E", E, h - L * rs + rs**2 * e),
    ("H", H, h * h + h - L * rs - u * rs**2 + rs**3 * g),
]:
    check("second_" + name, F.subs({d: 1 - z, r: rs, s: rs * is_, t: rs * js}) - note)
check("e+v_part1", e + v + is_ * (v - (1 - z) + L * js))
check("e+v_part2", e + v - v * (v - 1) * Ns)
check("g_relation", g - e - (is_ + js) * (e + v))
hs = -rs * (v - 1) * (1 + v * rs * Ns)
check("h_from_E", hs - L * rs + rs**2 * e)
R0 = 1 - u - rs + u * hs
check("R0", R0 - v * (v - 1) * rs**2 * (1 - u * Ns))
H0 = (h * h + h - L * rs - u * rs**2 + rs**3 * g).subs(h, hs)
mid = v * rs**2 * (v - 1) * (1 + v * rs * Ns) * (1 - u * Ns)
check("H_middle", H0 - mid)
check("H_final", H0 - v * hs * R0 / ((u - 1) * (v - 1)))

# Audit denominators of the displayed rational substitutions, including the specialized chart.
allowed = [d, v, z, u - d, u - v, z - v, u - 1, v - 1, z - 1, d - 1, u + z - 1]
variables = (u, z, d, v)


def normalized_factor(polynomial):
    return sp.Poly(polynomial, *variables).monic().as_expr()


allowed = {normalized_factor(factor) for factor in allowed}
for expression in [ga, rsol, ssol, tsol, rs, js, is_, Ns, e, g, hs, R0, H0, mid]:
    denominator = sp.fraction(sp.factor(expression))[1]
    coefficient, factors = sp.factor_list(denominator, *variables)
    require(coefficient.is_Integer, "nonintegral denominator factor coefficient")
    require(set(sp.factorint(abs(int(coefficient)))) <= {2}, "unexpected denominator prime")
    require(
        all(normalized_factor(factor) in allowed for factor, power in factors),
        "unexpected chart denominator",
    )
print("Rational-substitution denominator audit: PASS")

# Segment moment coefficients and the rational-function telescoping identity.
ex, ey, eu, ev, parameter, indeterminate = sp.symbols("ex ey eu ev parameter indeterminate")
edge_determinant = ex * ev - eu * ey
edge_terms = [
    1,
    ex + eu,
    ex * ex + ex * eu + eu * eu,
    ey + ev,
    2 * ex * ey + ex * ev + eu * ey + 2 * eu * ev,
    ey * ey + ey * ev + ev * ev,
]
for i, ((ix, iy), scale) in enumerate(
    zip([(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)], [1, 2, 3, 2, 6, 3])
):
    integral = sp.integrate(
        ((1 - parameter) * ex + parameter * eu) ** ix
        * ((1 - parameter) * ey + parameter * ev) ** iy,
        (parameter, 0, 1),
    )
    check(
        "segment_moment_" + str(i),
        scale * edge_determinant * integral - edge_determinant * edge_terms[i],
    )
check(
    "rational_telescoping",
    (indeterminate * (ev - ey) - edge_determinant) / ((indeterminate - ex) * (indeterminate - eu))
    - ev / (indeterminate - eu)
    + ey / (indeterminate - ex),
)

# The two columns arising from the rank lemma.
hex_alternating = invariants([0, 1, 0, 1, 0, 1], [0, 0, 1, r, h, t])
for i in range(3):
    check("hex_alternating_linear_" + str(i), hex_alternating[i])
check("hex_alternating_E", hex_alternating[3] - (h - 1) * r + h * t)
check("hex_alternating_G", hex_alternating[4] - 2 * hex_alternating[3])
check("hex_alternating_H", hex_alternating[5].subs(t, (h - 1) * r / h) - r * (h - 1) * (h + r) / h)
for i, expression in enumerate(hex_alternating):
    check("hex_family_moment_" + str(i), expression.subs({r: -h, t: 1 - h}))

# Keep the remainders in the last elimination before substituting i and j.
ii, jj = sp.symbols("i j")
dd, tau = 1 - z, z - v
ee = -z + tau*jj**2 + ii*(u-v+(v-dd)*jj)
gg = -z + tau*jj**3 + ii**2*(u-v+(v-dd)*jj) + ii*(u-z+(z-dd)*jj**2)
remainder = (u-dd)*ii - tau*(1-jj)
check("last_E_remainder", ee+v+ii*(v-dd+(u-v)*jj)-(1+jj)*remainder)
check("last_H_remainder", gg-ee-(ii+jj)*(ee+v)+jj*remainder)

require(invariants([0, 1, 0, 1], [0, 0, 1, 1])[:3] == (0, 0, 0), "quadrilateral")
require(invariants([0, 1, 0, 1, 0, 1], [0, 0, 1, 1, -1, 2]) == (0,)*6, "hexagon")
print("Shortest-cycle polygons: PASS")
