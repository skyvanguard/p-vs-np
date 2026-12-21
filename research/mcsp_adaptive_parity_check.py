"""Check parity biases and adaptive transcript distances in a small field."""

from collections import Counter
from fractions import Fraction
import random

from mcsp_recurrence_check import sequence


def transcript(table, masks, depth):
    node = 1
    for _ in range(depth):
        answer = (table & masks[node]).bit_count() % 2
        node = 2 * node + answer
    return node


def main():
    n, degree = 3, 5
    length = 1 << n
    tables = []
    for a in range(1 << degree):
        for b in range(1 << degree):
            bits = sequence(a, b, length, 0x25, degree)
            tables.append(sum(bit << i for i, bit in enumerate(bits)))
    epsilon = Fraction(length - 1, 1 << degree)
    max_bias = max(abs(Fraction(sum(1 if (table & mask).bit_count() % 2 == 0 else -1
                                    for table in tables), len(tables)))
                   for mask in range(1, 1 << length))
    assert max_bias <= epsilon

    rng = random.Random(42)
    max_distance = Fraction(0)
    for depth in range(1, 5):
        bound = ((1 << depth) - 1) * epsilon / 2
        for _ in range(30):
            masks = {node: rng.randrange(1, 1 << length)
                     for node in range(1, 1 << depth)}
            generated = Counter(transcript(table, masks, depth) for table in tables)
            uniform = Counter(transcript(table, masks, depth) for table in range(1 << length))
            distance = sum(abs(Fraction(generated[leaf], len(tables)) -
                               Fraction(uniform[leaf], 1 << length))
                           for leaf in range(1 << depth, 1 << (depth + 1))) / 2
            assert distance <= bound
            max_distance = max(max_distance, distance)
    print(f"max bias={max_bias}; max sampled tree distance={max_distance}")


if __name__ == "__main__":
    main()
