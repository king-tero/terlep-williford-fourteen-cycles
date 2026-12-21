"""Independent small-field enumeration of normalized polygons and affine bases."""

from itertools import permutations, product
import json
from common import require


class Field:
    def __init__(self, q):
        require(q in (2, 3, 4, 5, 7, 8, 9, 11, 16, 25), "unsupported field order for polygon enumeration")
        self.q = q
        self.p = {4: 2, 8: 2, 9: 3, 16: 2, 25: 5}.get(q, q)
        self.add = [[(a + b) % q for b in range(q)] for a in range(q)]
        self.mul = [[a * b % q for b in range(q)] for a in range(q)]
        if q in (4, 8, 16):
            modulus = {4: 0b111, 8: 0b1011, 16: 0b10011}[q]
            for a, b in product(range(q), repeat=2):
                self.add[a][b] = a ^ b
                z, t = 0, a
                for bit in range(q.bit_length() - 1):
                    if b >> bit & 1:
                        z ^= t
                    t <<= 1
                    if t >= q:
                        t ^= modulus
                self.mul[a][b] = z
        if q in (9, 25):
            p = self.p
            offset = 1 if q == 9 else 2
            for a, b in product(range(q), repeat=2):
                a0, a1, b0, b1 = a % p, a // p, b % p, b // p
                self.add[a][b] = (a0 + b0) % p + p * ((a1 + b1) % p)
                self.mul[a][b] = (a0 * b0 - offset * a1 * b1) % p + p * ((a0 * b1 + a1 * b0) % p)
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.sub = [[self.add[a][self.neg[b]] for b in range(q)] for a in range(q)]
        self.inv = [0] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]


def moments(xs, ys, f):
    add, sub, mul = f.add, f.sub, f.mul
    out = [0] * 6
    for i in range(len(xs)):
        x, y, u, v = xs[i], ys[i], xs[(i + 1) % len(xs)], ys[(i + 1) % len(xs)]
        w = sub[mul[x][v]][mul[u][y]]
        terms = [
            1,
            add[x][u],
            add[add[mul[x][x]][mul[x][u]]][mul[u][u]],
            add[y][v],
            add[add[mul[2 % f.p][mul[x][y]]][mul[x][v]]][add[mul[u][y]][mul[2 % f.p][mul[u][v]]]],
            add[add[mul[y][y]][mul[y][v]]][mul[v][v]],
        ]
        out = [add[a][mul[w][b]] for a, b in zip(out, terms)]
    return out


def corners(xs, ys, f):
    sub, mul = f.sub, f.mul
    for i in range(len(xs)):
        j, k = (i + 1) % len(xs), (i + 2) % len(xs)
        if mul[sub[xs[j]][xs[i]]][sub[ys[k]][ys[j]]] == mul[sub[ys[j]][ys[i]]][sub[xs[k]][xs[j]]]:
            return False
    return True


def normalized_polygons(q, length):
    f = Field(q)
    solutions = []
    for suffix_x in product(range(q), repeat=length - 3):
        xs = (0, 1, 0) + suffix_x
        for suffix_y in product(range(q), repeat=length - 3):
            ys = (0, 0, 1) + suffix_y
            if corners(xs, ys, f) and not any(moments(xs, ys, f)):
                solutions.append((xs, ys))
    if length == 6:
        expected = [((0, 1, 0, 1, 0, 1), (0, 0, 1, (-h) % q, h, (1 - h) % q)) for h in range(2, q)]
        require(set(solutions) == set(expected), "normalized hexagon classification")
    else:
        require(not solutions, "unexpected normalized heptagon")
    return {
        "q": q,
        "vertices": length,
        "all_normalized_tuples": q ** (2 * (length - 3)),
        "nondegenerate_zero_moment_solutions": len(solutions),
    }


def basis_count(q):
    f = Field(q)
    add, sub, mul = f.add, f.sub, f.mul
    total = 0
    special = 0
    half = f.inv[2]
    for h in range(2, q):
        forbidden = {0, 1, add[h][1], mul[2][h], sub[mul[2][h]][1], sub[h][1]}
        exception_size = 2 if f.p == 3 else 4
        require(
            len(forbidden) == (exception_size if h in {f.neg[1], 2, half} else 6),
            "forbidden slope multiplicity",
        )
        special += len(forbidden) == exception_size
        # Enumerate horizontal components directly, without the forbidden-ratio formula.
        horizontal = 0
        for ux, vx in product(range(q), repeat=2):
            xx = [0, ux, vx, sub[ux][mul[h][vx]], mul[h][vx], add[ux][mul[sub[1][h]][vx]]]
            if all(xx[i] != xx[(i + 1) % 6] for i in range(6)):
                horizontal += 1
        # Each nonzero (ux,vx) admits exactly q(q-1) vertical pairs with nonzero determinant.
        total += horizontal * q * (q - 1)
    expected = q * (q - 1) ** 2 * (q * q - 7 * q + (14 if f.p == 3 else 16))
    require(total == expected, "enumerated basis count disagrees with formula")
    require(special == (1 if f.p == 3 else 3), "number of exceptional parameters")
    if q in (3, 5, 7, 9):
        direct = 0
        for h in range(2, q):
            for ux, uy, vx, vy in product(range(q), repeat=4):
                if mul[ux][vy] == mul[uy][vx]:
                    continue
                xx = [0, ux, vx, sub[ux][mul[h][vx]], mul[h][vx], add[ux][mul[sub[1][h]][vx]]]
                direct += all(xx[i] != xx[(i + 1) % 6] for i in range(6))
        require(direct == total, "full four-coordinate basis enumeration")
    extra = 0
    if f.p == 3:
        for h in range(2, q):
            for r in range(1, q):
                t = mul[mul[sub[h][1]][r]][f.inv[h]]
                xs = (0, 1, 0, 1, 0, 1)
                ys = (0, 0, 1, r, h, t)
                require(corners(xs, ys, f), "nonproper alternating columns")
                values = moments(xs, ys, f)
                require(not any(values[:5]), "nonclosing ternary hexagon")
                require(bool(values[5]) == (r != f.neg[h]), "rank-one tensor test")
                extra += bool(values[5]) * q * (q - 1) ** 2
        require(extra == q * (q - 1) ** 2 * (q - 2) ** 2, "additional ternary cycles")
    count = (total + extra) * q**8
    require(count % 12 == 0, "nonintegral total cycle formula")
    return {
        "q": q,
        "rank_zero_bases_and_parameters": total,
        "rank_one_bases_and_parameters": extra,
        "total_twelve_cycle_formula": count // 12,
        "exceptional_parameters": special,
        "cycles_through_edge_formula": (total + extra) // q,
    }


def word_orbits():
    def allowed(w):
        for a in set(w):
            if w.count(a) < 2:
                return False
            if sum(w[i] == a and w[(i + 1) % len(w)] == a for i in range(len(w))) == 1:
                return False
        return all(not (w[i] == w[(i + 1) % len(w)] == w[(i + 2) % len(w)]) for i in range(len(w)))

    def orbit(w):
        out = set()
        for perm in permutations(range(3)):
            a = tuple(perm[x] for x in w)
            for b in (a, a[::-1]):
                for j in range(len(w)):
                    out.add(b[j:] + b[:j])
        return out

    words = {w for w in product(range(3), repeat=7) if allowed(w)}
    reps = []
    while words:
        w = min(words)
        reps.append(w)
        words -= orbit(w)
    require(len(reps) == 2, "zero-pole heptagon word count")
    supplied = [(0, 1, 0, 1, 2, 0, 2), (0, 1, 0, 2, 0, 1, 2)]
    require(all(any(w in orbit(r) for r in reps) for w in supplied), "heptagon word coverage")
    six = [w for w in ((0, 1, 0) + s for s in product(range(3), repeat=3)) if allowed(w)]
    require(
        set(six) == {(0, 1, 0, 0, 1, 0), (0, 1, 0, 1, 0, 1), (0, 1, 0, 2, 1, 2)},
        "hexagon word list",
    )
    valid_charts = 0
    for suffix in product(range(6), repeat=4):
        xs = (0, 1, 0) + suffix
        if any(xs[i] == xs[(i + 1) % 7] == xs[(i + 2) % 7] for i in range(7)):
            continue
        valid = True
        for a in set(xs):
            vertical = any(xs[i] == xs[(i + 1) % 7] == a for i in range(7))
            if xs.count(a) > 1 + int(vertical) + int(a == 0):
                valid = False
                break
        if not valid:
            continue
        if xs[6] == 0:
            xs = (xs[2], xs[1], xs[0], xs[6], xs[5], xs[4], xs[3])
        u, z, d, v = xs[3:]
        require(
            all([d, v, z, u - d, u - v, z - v, u - 1, v - 1, z - 1, d - 1]),
            "uncovered pole-pattern denominator",
        )
        valid_charts += 1
    require(valid_charts > 0, "empty nonzero-pole chart test")
    return {
        "heptagon_orbits": reps,
        "normalized_hexagon_words": six,
        "nonzero_pole_patterns_checked": 6**4,
        "admissible_nonzero_pole_patterns": valid_charts,
    }


if __name__ == "__main__":
    result = {
        "word_classes": word_orbits(),
        "normalized_polygons": [
            normalized_polygons(5, 6),
            normalized_polygons(7, 6),
            normalized_polygons(5, 7),
            normalized_polygons(7, 7),
        ],
        "basis_counts": [basis_count(q) for q in (3, 5, 7, 9, 11, 25)],
        "status": "PASS",
    }
    print(json.dumps(result, indent=2))
