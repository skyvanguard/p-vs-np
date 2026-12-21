"""Finite checks for the digit-polynomial argument in note 49."""

from itertools import combinations

from periodic_symmetric_sampler import periodic_parameters, sample_periodic


def algebraic_degree(values, n):
    coefficients = values[:]
    for bit in range(n):
        for mask in range(1 << n):
            if mask & (1 << bit):
                coefficients[mask] ^= coefficients[mask ^ (1 << bit)]
    return max((i.bit_count() for i, c in enumerate(coefficients) if c), default=0)


if __name__ == "__main__":
    n = 5
    monomials = [0] + [1 << i for i in range(n)]
    for r in (1, 2, 3):
        for count in range(len(monomials) + 1):
            for terms in combinations(monomials, count):
                weights = [sum((x & t) == t for t in terms) for x in range(1 << n)]
                for character in range(1 << r):
                    values = [(w & character).bit_count() % 2 for w in weights]
                    assert algebraic_degree(values, n) <= 1 << (r - 1)
    width, degree, m = periodic_parameters(1024, 2)
    assert width * 2 <= degree
    assert sample_periodic(1024, 2, 0) == 0
    assert 0 <= sample_periodic(1024, 2, (1 << (2 * degree * m)) - 1) < 1 << 1024
    print("Count characters and sampler parameters passed.")
