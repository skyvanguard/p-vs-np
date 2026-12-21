"""Comprobaciones finitas para la investigación 27."""

from itertools import combinations


def main():
    ell, degree = 4, 2
    monomials = [
        sum(1 << i for i in subset)
        for size in range(degree + 1)
        for subset in combinations(range(ell), size)
    ]
    tables = [
        sum(1 << x for x in range(1 << ell) if x & mask == mask)
        for mask in monomials
    ]
    words = [0]
    for table in tables:
        words += [word ^ table for word in words]
    assert len(set(words)) == 1 << len(tables)
    assert min(word.bit_count() for word in words if word) == 1 << (ell - degree)

    inputs = [sum(1 << x for x in range(1 << ell) if x & (1 << i))
              for i in range(ell)]
    mask = (1 << (1 << ell)) - 1
    for count in range(4):
        for positions in combinations(range(1 << ell), count):
            for values in range(1 << count):
                terms, gates = [], 0
                for i, position in enumerate(positions):
                    if not (values >> i) & 1:
                        continue
                    literals = []
                    for bit, variable in enumerate(inputs):
                        if position & (1 << bit):
                            literals.append(variable)
                        else:
                            literals.append(mask ^ variable)
                            gates += 1
                    term = literals[0]
                    for literal in literals[1:]:
                        term &= literal
                        gates += 1
                    terms.append(term)
                table = 0
                for term in terms:
                    table |= term
                gates += max(0, len(terms) - 1)
                if not terms:
                    table = inputs[0] & (mask ^ inputs[0])
                    gates = 2
                assert gates <= max(2, 2 * count * ell - 1)
                assert all((table >> x) & 1 == (values >> i) & 1
                           for i, x in enumerate(positions))
    print("Correcto: independencia, peso mínimo y extensiones finitas.")


if __name__ == "__main__":
    main()
