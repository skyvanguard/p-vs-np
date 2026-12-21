"""Check small-bias field sequences and their recurrence detector."""

import random

from mcsp_polynomial_check import multiply


def sequence(a, b, length, modulus, degree):
    value = a
    result = []
    for _ in range(length):
        result.append(value & 1)
        value = multiply(value, b, modulus, degree)
    return result


def solve_recurrence(prefix, degree):
    """Find c with sum(c[j]*s[i+j]) = s[i+degree], over F2."""
    rows = [sum(prefix[i + j] << j for j in range(degree)) |
            (prefix[i + degree] << degree) for i in range(degree)]
    pivots = []
    for col in range(degree):
        pivot = next((i for i in range(len(pivots), degree) if rows[i] >> col & 1), None)
        if pivot is None:
            continue
        dest = len(pivots)
        rows[dest], rows[pivot] = rows[pivot], rows[dest]
        for i in range(degree):
            if i != dest and rows[i] >> col & 1:
                rows[i] ^= rows[dest]
        pivots.append(col)
    if any(row == 1 << degree for row in rows):
        return None
    return sum(((rows[i] >> degree) & 1) << col for i, col in enumerate(pivots))


def accepts_recurrence(bits, degree):
    stream = iter(bits)
    prefix = [next(stream) for _ in range(2 * degree)]
    coefficients = solve_recurrence(prefix, degree)
    if coefficients is None:
        return False
    window = sum(bit << j for j, bit in enumerate(prefix[-degree:]))
    for bit in stream:
        if (window & coefficients).bit_count() % 2 != bit:
            return False
        window = (window >> 1) | (bit << (degree - 1))
    return True


if __name__ == "__main__":
    # GF(32), N=8. Count each nonzero parity bias exactly.
    masks = []
    for a in range(32):
        for b in range(32):
            bits = sequence(a, b, 8, 0x25, 5)
            masks.append(sum(bit << i for i, bit in enumerate(bits)))
    biases = [abs(sum(1 if (mask & test).bit_count() % 2 == 0 else -1
                      for mask in masks)) for test in range(1, 256)]
    assert max(biases) <= 7 * len(masks) // 32
    rng = random.Random(42)
    for _ in range(300):
        bits = sequence(rng.randrange(256), rng.randrange(256), 32, 0x11B, 8)
        assert accepts_recurrence(bits, 8)
    random_accepts = sum(accepts_recurrence((rng.randrange(2) for _ in range(32)), 8)
                         for _ in range(1000))
    print(f"max parity bias={max(biases)}/{len(masks)}; random accepts={random_accepts}/1000")
