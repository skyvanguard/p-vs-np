"""Check the recurrence complexity of products of field sequences."""

import random

from mcsp_polynomial_check import multiply


def polynomial_remainder(x, y):
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def polynomial_gcd(x, y):
    while y:
        x, y = y, polynomial_remainder(x, y)
    return x


def irreducible(modulus, degree):
    x = 2
    for i in range(1, degree + 1):
        x = multiply(x, x, modulus, degree)
        if i <= degree // 2 and polynomial_gcd(x ^ 2, modulus) != 1:
            return False
    return x == 2


def linear_complexity(bits):
    """Berlekamp–Massey over F2."""
    c = previous = 1
    length, distance = 0, 1
    for i, bit in enumerate(bits):
        discrepancy = bit
        for j in range(1, length + 1):
            discrepancy ^= ((c >> j) & 1) & bits[i - j]
        if discrepancy:
            old = c
            c ^= previous << distance
            if 2 * length <= i:
                length = i + 1 - length
                previous, distance = old, 1
            else:
                distance += 1
        else:
            distance += 1
    return length


def roots_for(bases, modulus, degree):
    conjugates = []
    for base in bases:
        orbit = []
        for _ in range(degree):
            orbit.append(base)
            base = multiply(base, base, modulus, degree)
        conjugates.append(orbit)
    products = [1]
    for orbit in conjugates[1:]:
        products = [multiply(x, y, modulus, degree) for x in products for y in orbit]
    return conjugates[0] + products


def product_sequence(a, b, length, modulus, degree):
    states = list(a)
    result = []
    for _ in range(length):
        result.append((states[0] & 1) ^ int(all(x & 1 for x in states[1:])))
        states = [multiply(x, y, modulus, degree) for x, y in zip(states, b)]
    return result


if __name__ == "__main__":
    n, degree, d = 10, 13, 2
    modulus = next(p for p in range((1 << degree) | 1, 1 << (degree + 1), 2)
                   if irreducible(p, degree))
    rng = random.Random(42)
    expected = degree ** d + degree
    for attempt in range(1, 1001):
        bases = [rng.randrange(1, 1 << degree) for _ in range(d + 1)]
        roots = roots_for(bases, modulus, degree)
        if len(set(roots)) == expected:
            break
    else:
        raise AssertionError("no distinct-root example found")
    a = [rng.randrange(1, 1 << degree) for _ in bases]
    bits = product_sequence(a, bases, 1 << n, modulus, degree)
    assert 2 * expected <= len(bits)
    assert linear_complexity(bits[:2 * expected]) == expected
    print(f"field degree={degree}, distinct roots={expected}, prefix complexity={expected}, attempts={attempt}")
