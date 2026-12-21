"""Evaluate count digits via elementary symmetric polynomials modulo a prime."""

from math import isqrt


def validate(p, r):
    if p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
    if r < 1:
        raise ValueError("r must be positive")


def degree_bound(width, p, r):
    validate(p, r)
    if width < 0:
        raise ValueError("width must be nonnegative")
    return width * p ** (r - 1)


def count_digits(values, p, r):
    """Return digits using e_(p^j)(values) mod p, least significant first."""
    validate(p, r)
    limit = p ** (r - 1)
    coefficients = [1] + [0] * limit
    for value in values:
        if value not in (0, 1):
            raise ValueError("terms must be bits")
        for j in range(limit, 0, -1):
            coefficients[j] = (coefficients[j] + value * coefficients[j - 1]) % p
    return tuple(coefficients[p ** j] for j in range(r))
