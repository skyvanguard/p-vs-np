"""Check the coset-parity distinguisher for finite-field polynomials."""

import random


def multiply(x, y, modulus, n):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & (1 << n):
            x ^= modulus
    return result


def polynomial(coefficients, x, modulus, n):
    result = 0
    for coefficient in reversed(coefficients):
        result = multiply(result, x, modulus, n) ^ coefficient
    return result


def permutations(n):
    mask = (1 << n) - 1
    return [lambda x: x, lambda x: (x + 1) & mask,
            lambda x: x ^ (((x & 1) & ((x >> 1) & 1)) << 2)]


def coset_test(table, n, b, candidates, count):
    for permutation in candidates:
        parity = [0] * count
        for x in range(1 << n):
            coset = permutation(x) >> (b + 1)
            if coset < count:
                parity[coset] ^= table[x]
        if not any(parity):
            return True
    return False


def random_low_degree_map(n, degree, rng):
    """Return a possibly non-injective coordinatewise ANF map."""
    from itertools import combinations

    monomials = [sum(1 << i for i in subset)
                 for size in range(degree + 1)
                 for subset in combinations(range(n), size)]
    coordinates = [[term for term in monomials if rng.randrange(2)] for _ in range(n)]

    def evaluate(x):
        return sum((sum((x & term) == term for term in terms) & 1) << i
                   for i, terms in enumerate(coordinates))

    return evaluate


if __name__ == "__main__":
    rng = random.Random(42)
    checks = 0
    for n, modulus, b, count in ((4, 0x13, 1, 4), (8, 0x11B, 3, 4)):
        assert all(any(multiply(x, y, modulus, n) == 1
                       for y in range(1, 1 << n)) for x in range(1, 1 << n))
        candidates = permutations(n)
        for permutation in candidates:
            assert len({permutation(x) for x in range(1 << n)}) == 1 << n
            for _ in range(40):
                coefficients = [rng.randrange(1 << n) for _ in range(1 << b)]
                table = [polynomial(coefficients, permutation(x), modulus, n) & 1
                         for x in range(1 << n)]
                assert coset_test(table, n, b, candidates, count)
                checks += 1
    accepted = sum(coset_test([(table >> x) & 1 for x in range(16)],
                              4, 1, permutations(4), 4)
                   for table in range(1 << 16))
    assert accepted <= 3 * (1 << 16) // 16
    for degree in (1, 2):
        n, b, modulus = 8, 3, 0x11B
        for _ in range(30):
            mapping = random_low_degree_map(n, degree, rng)
            coefficients = [rng.randrange(1 << n) for _ in range(1 << b)]
            width = 1 << (b * degree + 1)
            parity = 0
            for x in range(width):
                parity ^= polynomial(coefficients, mapping(x), modulus, n) & 1
            assert parity == 0
            checks += 1
    print(f"{checks} generated tables accepted; {accepted}/65536 uniform tables accepted")
