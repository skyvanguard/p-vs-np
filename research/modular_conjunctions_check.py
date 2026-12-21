"""Exhaustively check the modular-polynomial reduction on small inputs."""

from itertools import product

from modular_conjunctions import evaluate, weighted_sum


if __name__ == "__main__":
    terms = [(3, (0, 1), (2,)), (5, (), (0, 3)),
             (4, (1,), (1,)), (-2, (2,), ()), (7, (2,), ())]
    for modulus in (4, 6, 12, 15):
        polynomial = weighted_sum(terms, modulus)
        assert max(map(len, polynomial), default=0) <= 3
        for bits in product((0, 1), repeat=4):
            direct = sum(weight for weight, pos, neg in terms
                         if all(bits[i] for i in pos)
                         and all(not bits[i] for i in neg)) % modulus
            assert evaluate(polynomial, bits, modulus) == direct
    print("Weighted conjunction reductions passed modulo 4, 6, 12, 15.")
