"""Comprueba independencia de evaluaciones en GF(8)."""

from collections import Counter
from itertools import combinations, product


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011  # x³ + x + 1
    return result


def main():
    evaluations = []
    for coefficients in product(range(8), repeat=3):
        values = []
        for x in range(8):
            value = 0
            for coefficient in reversed(coefficients):
                value = multiply(value, x) ^ coefficient
            values.append(value)
        evaluations.append(values)

    for positions in combinations(range(8), 3):
        field_counts = Counter(tuple(row[i] for i in positions) for row in evaluations)
        bit_counts = Counter(tuple(row[i] & 1 for i in positions) for row in evaluations)
        assert len(field_counts) == 8 ** 3 and set(field_counts.values()) == {1}
        assert len(bit_counts) == 2 ** 3 and set(bit_counts.values()) == {64}
    print("Correcto: independencia de tres evaluaciones y de sus bits en GF(8).")


if __name__ == "__main__":
    main()
