"""Comprueba el diseño de grafos sobre GF(8)."""

from itertools import combinations, product


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return result


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = multiply(value, x) ^ coefficient
    return value


def main():
    graphs = [frozenset((x, evaluate(coefficients, x)) for x in range(8))
              for coefficients in product(range(8), repeat=3)]
    assert len(set(graphs)) == 8 ** 3
    assert all(len(left & right) <= 2 for left, right in combinations(graphs, 2))
    print("Correcto: grafos distintos con intersección de a lo sumo dos puntos.")


if __name__ == "__main__":
    main()
