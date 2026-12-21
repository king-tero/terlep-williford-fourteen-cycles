"""Polynomial invariants and explicit failures that remain active under python -O."""


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def side(x, y, u, v):
    w = x * v - u * y
    return (
        w,
        w * (x + u),
        w * (x * x + x * u + u * u),
        w * (y + v),
        w * (2 * x * y + x * v + u * y + 2 * u * v),
        w * (y * y + y * v + v * v),
    )


def invariants(xs, ys):
    require(len(xs) == len(ys) > 0, "incompatible coordinate lists")
    return tuple(map(sum, zip(*(side(xs[i - 1], ys[i - 1], xs[i], ys[i]) for i in range(len(xs))))))
