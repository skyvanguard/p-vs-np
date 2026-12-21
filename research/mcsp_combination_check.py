"""Check odd-parity Boolean combinations of field sequences."""

import random

from mcsp_polynomial_check import multiply
from mcsp_product_check import irreducible, linear_complexity


def anf(table, d):
    result = list(table)
    for bit in range(d):
        for x in range(1 << d):
            if x & (1 << bit):
                result[x] ^= result[x ^ (1 << bit)]
    return result


def orbit(x, modulus, degree):
    result = []
    for _ in range(degree):
        result.append(x)
        x = multiply(x, x, modulus, degree)
    return result


def expected_roots(bases, coefficients, modulus, degree):
    orbits = [orbit(b, modulus, degree) for b in bases]
    roots = list(orbits[0])
    for subset, coefficient in enumerate(coefficients):
        if not coefficient:
            continue
        products = [1]
        for j in range(len(bases) - 1):
            if subset >> j & 1:
                products = [multiply(x, y, modulus, degree)
                            for x in products for y in orbits[j + 1]]
        roots.extend(products)
    return roots


def sequence(a, b, truth, length, modulus, degree):
    states = list(a)
    output = []
    for _ in range(length):
        index = sum((value & 1) << j for j, value in enumerate(states[1:]))
        output.append((states[0] & 1) ^ truth[index])
        states = [multiply(x, y, modulus, degree) for x, y in zip(states, b)]
    return output


if __name__ == "__main__":
    degree, d = 13, 2
    modulus = next(p for p in range((1 << degree) | 1, 1 << (degree + 1), 2)
                   if irreducible(p, degree))
    rng = random.Random(42)
    checked = 0
    for _ in range(100):
        truth = [rng.randrange(2) for _ in range((1 << d) - 1)]
        truth.append(1 ^ (sum(truth) & 1))
        coefficients = anf(truth, d)
        for _ in range(100):
            bases = [rng.randrange(1, 1 << degree) for _ in range(d + 1)]
            roots = expected_roots(bases, coefficients, modulus, degree)
            if len(set(roots)) == len(roots):
                break
        else:
            continue
        a = [rng.randrange(1, 1 << degree) for _ in bases]
        bits = sequence(a, bases, truth, 2 * len(roots), modulus, degree)
        assert linear_complexity(bits) == len(roots)
        checked += 1
    assert checked == 100
    print(f"{checked} distinct-root combinations checked")
