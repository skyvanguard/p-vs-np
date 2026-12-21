"""Comprueba bloques de bajo sesgo y selección con conteos aproximados."""

from math import ceil, log2

from mcsp_small_size_check import truth_tables


def remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def irreducible(degree):
    for polynomial in range(1 << degree, 1 << (degree + 1)):
        if all(remainder(polynomial, divisor)
               for d in range(1, degree // 2 + 1)
               for divisor in range(1 << d, 1 << (d + 1))):
            return polynomial
    raise AssertionError("No se encontró un polinomio irreducible")


def multiply(a, b, modulus):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return result


def offsets(ell, v):
    degree = ceil(log2(4 * ell * v))
    modulus = irreducible(degree)
    result = []
    for a in range(1 << degree):
        for b in range(1 << degree):
            value, power = 0, 1
            for i in range(ell):
                value |= (multiply(a, power, modulus) & 1) << i
                power = multiply(power, b, modulus)
            result.append(value)
    return result


def main():
    ell, v = 3, 2
    n = 1 << ell
    shifts = offsets(ell, v)
    for character in range(1, n):
        bias = abs(sum(1 if (character & z).bit_count() % 2 == 0 else -1
                       for z in shifts)) / len(shifts)
        assert bias <= 1 / (4 * v)
    blocks = [sum(1 << i for i in {u ^ z for z in shifts}) for u in range(n)]
    for subset in range(1 << n):
        if subset.bit_count() >= ceil(n / v):
            assert sum(not (block & subset) for block in blocks) * 16 <= n

    candidates = truth_tables(ell, 1)
    rounds = ceil(log2(len(candidates))) + 1
    for x in range(1 << n):
        remaining = candidates[:]
        for _ in range(rounds):
            groups = [[c for c in remaining if not ((c ^ x) & block)]
                      for block in blocks]
            estimates = [0 if not group else
                         (2 * len(group) if u % 2 else (len(group) + 1) // 2)
                         for u, group in enumerate(groups)]
            remaining = groups[min(range(n), key=estimates.__getitem__)]
        if x in candidates:
            assert remaining
        if all((x ^ c).bit_count() >= ceil(n / v) for c in candidates):
            assert not remaining
    print("Correcto: sesgo, bloques y selección en el caso finito.")


if __name__ == "__main__":
    main()
