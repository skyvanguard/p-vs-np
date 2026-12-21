"""Check the algebraic-degree obstruction for affine-composed truth tables."""

import random


def algebraic_degree(table, n):
    coefficients = list(table)
    for bit in range(n):
        for index in range(1 << n):
            if index & (1 << bit):
                coefficients[index] ^= coefficients[index ^ (1 << bit)]
    return max((i.bit_count() for i, c in enumerate(coefficients) if c), default=0)


def affine_table(n, k, rng):
    masks = [rng.randrange(1 << n) for _ in range(k)]
    offsets = rng.randrange(1 << k)
    g = [rng.randrange(2) for _ in range(1 << k)]
    table = []
    for x in range(1 << n):
        y = offsets
        for i, mask in enumerate(masks):
            y ^= ((x & mask).bit_count() & 1) << i
        table.append(g[y])
    return table


def grouped_and_table(n, rng):
    """Use a random partition into pairs as a nonlinear compression."""
    variables = list(range(n))
    rng.shuffle(variables)
    masks = [(1 << a) | (1 << b)
             for a, b in zip(variables[::2], variables[1::2])]
    g = [rng.randrange(2) for _ in range(1 << len(masks))]
    return [g[sum(int(x & mask == mask) << i for i, mask in enumerate(masks))]
            for x in range(1 << n)]


if __name__ == "__main__":
    rng = random.Random(42)
    checks = 0
    for n in range(2, 9):
        for k in range(1, n):
            for _ in range(20):
                table = affine_table(n, k, rng)
                assert algebraic_degree(table, n) <= k
                assert sum(table) % 2 == 0
                assert sum(table[:1 << (k + 1)]) % 2 == 0
                # Every aligned (k+1)-dimensional coordinate subcube.
                width = 1 << (k + 1)
                assert all(sum(table[i:i + width]) % 2 == 0
                           for i in range(0, 1 << n, width))
                checks += 1
        and_table = [int(x == (1 << n) - 1) for x in range(1 << n)]
        assert algebraic_degree(and_table, n) == n
        assert sum(and_table) % 2 == 1
        if n % 2 == 0:
            for _ in range(20):
                table = grouped_and_table(n, rng)
                assert table[0] == table[1]
    print(f"{checks} affine tables checked; AND controls passed")
