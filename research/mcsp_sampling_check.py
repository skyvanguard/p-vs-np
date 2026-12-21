"""Check the sampling argument on a small family of truth tables."""

from fractions import Fraction
from itertools import product
import random


def main():
    n, v = 4, 2
    tables = list(product(range(2), repeat=n))
    # A toy family consisting of constants and literals on two inputs.
    family = [(0,) * n, (1,) * n]
    for bit in range(2):
        for sign in range(2):
            family.append(tuple(((i >> bit) & 1) ^ sign for i in range(n)))
    far = [x for x in tables if all(sum(a != b for a, b in zip(x, y)) * v >= n
                                    for y in family)]
    assert far
    for x in far:
        for y in family:
            matches = sum(x[i] == y[i] for i in range(n))
            # Enumerate all samples for a short round.
            count = sum(all(x[i] == y[i] for i in indices)
                        for indices in product(range(n), repeat=3))
            assert Fraction(count, n ** 3) == Fraction(matches, n) ** 3
            assert Fraction(count, n ** 3) <= Fraction(v - 1, v) ** 3

    rng = random.Random(42)
    rounds = [[rng.randrange(n) for _ in range(10)] for _ in range(n)]

    def accepts(x):
        return all(any(all(x[i] == y[i] for i in indices) for y in family)
                   for indices in rounds)

    assert all(accepts(y) for y in family)
    assert not any(accepts(x) for x in far)
    print(f"checked {len(family)} positive and {len(far)} far toy tables")


if __name__ == "__main__":
    main()
