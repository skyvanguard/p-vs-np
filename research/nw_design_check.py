"""Check the polynomial NW design used in note 45 on small fields."""

from itertools import combinations
from random import Random


def polynomial_remainder(value, divisor):
    while value and value.bit_length() >= divisor.bit_length():
        value ^= divisor << (value.bit_length() - divisor.bit_length())
    return value


def irreducible_polynomial(degree):
    for candidate in range((1 << degree) | 1, 1 << (degree + 1), 2):
        if all(polynomial_remainder(candidate, divisor)
               for d in range(1, degree // 2 + 1)
               for divisor in range(1 << d, 1 << (d + 1))):
            return candidate
    raise ValueError("no irreducible polynomial found")


def multiply(x, y, modulus, degree):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & (1 << degree):
            x ^= modulus
    return result


def make_design(outputs, degree):
    if outputs < 1 or degree < 1:
        raise ValueError("outputs and degree must be positive")
    q = 1 << degree
    modulus = irreducible_polynomial(degree)
    h, capacity = 1, q
    while capacity < outputs:
        h += 1
        capacity *= q
    sets = []
    for index in range(outputs):
        coefficients = [(index >> (degree * j)) & (q - 1) for j in range(h)]
        points = []
        for x in range(q):
            value = 0
            for coefficient in reversed(coefficients):
                value = multiply(value, x, modulus, degree) ^ coefficient
            points.append(x * q + value)
        sets.append(tuple(points))
    return sets, h


if __name__ == "__main__":
    rng = Random(42)
    for outputs, degree in ((4, 1), (16, 2), (40, 2), (32, 3), (100, 4)):
        sets, h = make_design(outputs, degree)
        q = 1 << degree
        assert all(len(set(points)) == q for points in sets)
        assert all(len(set(a) & set(b)) <= h - 1
                   for a, b in combinations(sets, 2))
        seed = [rng.randrange(2) for _ in range(q * q)]
        # A toy function checks the indexing order, not the hardness of H.
        values = [sum(seed[i] for i in points) % 2 for points in sets]
        assert len(values) == outputs
        print(f"n={outputs}, q={q}, h={h}, max overlap <= {h - 1}")
