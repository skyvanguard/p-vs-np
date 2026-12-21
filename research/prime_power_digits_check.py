"""Check the Lucas digit reduction on finite examples."""

from itertools import product

from prime_power_digits import count_digits, degree_bound


if __name__ == "__main__":
    for p, r in ((2, 3), (3, 2), (5, 2), (3, 3)):
        for length in range(9):
            for values in product((0, 1), repeat=length):
                total = sum(values)
                expected = tuple((total // p ** j) % p for j in range(r))
                assert count_digits(values, p, r) == expected
        assert degree_bound(4, p, r) == 4 * p ** (r - 1)
    print("Prime-power digit identities passed.")
