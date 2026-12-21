"""Construye separadores para instancias pequeñas por enumeración exhaustiva."""

from itertools import product


def truth_tables(ell, size):
    n = 1 << ell
    mask = (1 << n) - 1
    inputs = tuple(sum(((x >> i) & 1) << x for x in range(n)) for i in range(ell))
    initial = inputs
    found = set(initial)

    def visit(wires, remaining):
        if not remaining:
            return
        values = {mask ^ a for a in wires}
        values.update(a & b for a, b in product(wires, repeat=2))
        values.update(a | b for a, b in product(wires, repeat=2))
        found.update(values)
        if remaining > 1:
            for value in values:
                visit(wires + (value,), remaining - 1)

    visit(initial, size)
    return sorted(found)


class Separator:
    def __init__(self, n, tables, distance):
        self.n = n
        self.gates = []
        self.zero = self.gate("and", 0, self.gate("not", 0))
        width = n.bit_length()
        results = []
        for table in tables:
            count = [self.zero] * width
            for i in range(n):
                carry = self.gate("not", i) if (table >> i) & 1 else i
                for j in range(width):
                    a = count[j]
                    both = self.gate("and", a, carry)
                    either = self.gate("or", a, carry)
                    count[j] = self.gate("and", either, self.gate("not", both))
                    carry = both
            less = self.zero
            for j, bit in enumerate(count):
                negated = self.gate("not", bit)
                less = self.gate("or" if (distance >> j) & 1 else "and", negated, less)
            results.append(less)
        self.output = self.zero
        for result in results:
            self.output = self.gate("or", self.output, result)

    def gate(self, op, a, b=None):
        index = self.n + len(self.gates)
        self.gates.append((op, a, b))
        return index

    def evaluate(self, table):
        wires = [(table >> i) & 1 for i in range(self.n)]
        for op, a, b in self.gates:
            if op == "not":
                wires.append(1 ^ wires[a])
            elif op == "and":
                wires.append(wires[a] & wires[b])
            else:
                wires.append(wires[a] | wires[b])
        return wires[self.output]


def main():
    for ell, size, distance in [(2, 2, 2), (3, 1, 3)]:
        n = 1 << ell
        tables = truth_tables(ell, size)
        separator = Separator(n, tables, distance)
        for table in range(1 << n):
            expected = any((table ^ candidate).bit_count() < distance for candidate in tables)
            assert separator.evaluate(table) == expected
    print("Correcto: separadores comprobados en todas las tablas de dos tamaños.")


if __name__ == "__main__":
    main()
