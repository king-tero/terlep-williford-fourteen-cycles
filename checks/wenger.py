"""Cross-check the Wenger formula using the adjacency spectrum and Ihara–Bass."""
import sympy as sp
from common import require

q, a = sp.symbols("q a")


def choose(n, k):
    return sp.prod(n - j for j in range(k)) / sp.factorial(k)


def multiplicity(n, m, i):
    # Positive sign, or half the zero multiplicity at i = 0.
    return (n - 1) * choose(n, i) * sum(
        (-1)**k * choose(n - i, k) * n**(d - i - k)
        for d in range(i, m + 1) for k in range(d - i + 1)
    )


def trace(n, m):
    previous, current = sp.Integer(2), a
    for _ in range(2, 13):
        previous, current = current, sp.expand(a * current - (n - 1) * previous)
    terms = sp.Poly(current, a).terms()
    require(all(e % 2 == 0 for (e,), _ in terms), "unexpected odd power")

    def value(square):
        return sum(c * square**(e // 2) for (e,), c in terms)

    counts = [multiplicity(n, m, i) for i in range(m + 1)]
    require(sp.expand(1 + sum(counts) - n**(m + 1)) == 0, "spectrum size")
    components = n**(4 - m)
    eigenvalues = value(n*n) + sum(c * value(i * n) for i, c in enumerate(counts))
    return 2 * components * eigenvalues + 2 * (n**6 - 2 * n**5)


def per_edge(n):
    return (n-1)**2 * (n-2) * (n**3 - 7*n**2 + 36*n - 54)


if __name__ == "__main__":
    require(sp.expand(trace(q, 4) - 2 * q**6 * per_edge(q)) == 0, "Wenger trace")
    for n in (2, 3, 4):
        require(trace(n, n - 1) == 2 * n**6 * per_edge(n), f"Wenger trace over F_{n}")
    print("Wenger W4, nonbacktracking trace at length twelve, all field sizes: PASS")
