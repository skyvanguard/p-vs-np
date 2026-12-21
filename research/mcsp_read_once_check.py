"""Comprueba la indexación y una cota finita del generador por bloques."""

from itertools import product


def multiply(a, b, modulus):
    result = 0
    top = 1 << (modulus.bit_length() - 1)
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= modulus
    return result


def blocks(x, hashes, modulus):
    if not hashes:
        return [x]
    a, b = hashes[0]
    return (blocks(x, hashes[1:], modulus)
            + blocks(multiply(a, x, modulus) ^ b, hashes[1:], modulus))


def indexed_block(x, hashes, index, modulus):
    for level, (a, b) in enumerate(hashes):
        if index & (1 << (len(hashes) - level - 1)):
            x = multiply(a, x, modulus) ^ b
    return x


def main():
    # GF(4), con dos niveles, comprueba todos los índices y semillas.
    for x in range(4):
        for flat in product(range(4), repeat=4):
            hashes = list(zip(flat[::2], flat[1::2]))
            assert blocks(x, hashes, 0b111) == [
                indexed_block(x, hashes, i, 0b111) for i in range(4)]

    # GF(16), un nivel, anchura dos. La cota teórica es 1/4.
    tests = [
        lambda u, v: (u.bit_count() + v.bit_count()) % 2 == 0,
        lambda u, v: bool(u & 1) != bool(v & 2),
        lambda u, v: (v & 1) == (u.bit_count() % 2),
        lambda u, v: (v < 8) if u < 8 else (v % 2 == 0),
    ]
    uniform = [sum(test(u, v) for u, v in product(range(16), repeat=2)) / 256
               for test in tests]
    counts = [0] * len(tests)
    for x, a, b in product(range(16), repeat=3):
        u, v = blocks(x, [(a, b)], 0b10011)
        for i, test in enumerate(tests):
            counts[i] += test(u, v)
    assert all(abs(count / 4096 - p) <= 1 / 4
               for count, p in zip(counts, uniform))
    print("Correcto: indexación y cota en los casos finitos.")


if __name__ == "__main__":
    main()
