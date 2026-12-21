"""Check the rank calculation and the two exceptional counting arguments."""

from itertools import product
import sympy as sp
from common import invariants, require


def check_rank():
    a, b, c, d, e, f, rho = sp.symbols("a b c d e f rho")
    A, B, C, E, G, H = invariants([0, a, 1, c, 0, e], [0, b, 0, d, 1, f])
    S = b + e - 1
    formulas = {a: e + rho * S / b, c: e + rho, d: b - rho, f: b - rho * S / e}
    for expr in (A, B, E):
        require(sp.cancel(expr.subs(formulas)) == 0, "lower moments")
    determinant = sp.Matrix([A, B, E]).jacobian((d, a, f)).det()
    require(sp.expand(determinant - b * e) == 0, "unique affine solution")
    C, G, H = (sp.cancel(x.subs(formulas)) for x in (C, G, H))
    require(sp.cancel(C + rho**2 * S * (e - 1) / b) == 0, "quadratic C")
    require(sp.cancel(G + 2 * rho**2 * S) == 0, "quadratic G")
    require(sp.cancel(H + rho**2 * S * (b - 1) / e) == 0, "quadratic H")
    require(sp.cancel(4 * C * H - G**2 + 4 * rho**4 * S**3 / (b * e)) == 0, "rank obstruction")
    print("Three lower moments, rank matrix and determinant: PASS")


def check_two():
    words = {(0, 1) + tail for tail in product(range(3), repeat=4)}
    exact = {
        w
        for w in words
        if all(w[i] != w[i - 1] for i in range(6)) and all(w.count(x) == 2 for x in range(3))
    }
    require(
        {"".join(map(str, w)) for w in exact} == {"010212", "012012", "012021", "012102"},
        "cyclic word list",
    )
    q = sp.Symbol("q")
    total = (
        (q - 1) ** 3 * (q - 2) ** 2
        + 4 * (q - 1) ** 4 * (q - 2)
        + (q - 1) ** 2 * (q - 2) * (q - 3) * (q - 4) * (q - 5)
    )
    require(
        sp.expand(total - (q - 1) ** 2 * (q - 2) * (q**3 - 7 * q**2 + 36 * q - 54)) == 0,
        "binary count",
    )
    print("Even characteristic, cyclic words and sum of counts: PASS")


def check_three():
    x = [0, 1, 0, 1, 0, 1]
    y = [0, 0, 1, 2, 2, 1]
    require([v % 3 for v in invariants(x, y)] == [0, 0, 0, 0, 0, 1], "sixth moment may survive")
    require(invariants([a + b for a, b in zip(x, y)], y)[2] % 3 == 1, "inadmissible change of axes")
    from finite_geometry import Field, moments

    f = Field(9)
    for c in range(3, 9):
        new_x = [f.add[a][f.mul[c][b]] for a, b in zip(x, y)]
        require(all(new_x[i] != new_x[i - 1] for i in range(6)), "new vertical side")
        require(moments(new_x, y, f)[2] == f.mul[c][c] != 0, "shear with nonzero second moment")
    q = sp.Symbol("q")
    rank_zero = (q - 1) + (q - 3) * (q - 5)
    rank_one = (q - 2) ** 2
    require(sp.expand(rank_zero + rank_one - (2 * q * q - 11 * q + 18)) == 0, "ternary count")
    print("Characteristic three, rank-one example and sum of counts: PASS")


if __name__ == "__main__":
    check_rank()
    check_two()
    check_three()
