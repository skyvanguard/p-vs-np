"""Check the counting argument for essential inputs on a toy family."""

from itertools import combinations
from math import comb


def main():
    n, d, k = 12, 2, 8
    family = [0, 0b101010101010, 0b110011001100]
    assert len(family) * sum(comb(k, j) for j in range(d)) < 2 ** k
    checked = 0
    for positions in combinations(range(n), k):
        supported = (sum(((mask >> j) & 1) << p for j, p in enumerate(positions))
                     for mask in range(1 << k))
        assert any(all((x ^ y).bit_count() >= d for y in family) for x in supported)
        checked += 1
    print(f"checked {checked} ignored-position sets")


if __name__ == "__main__":
    main()
