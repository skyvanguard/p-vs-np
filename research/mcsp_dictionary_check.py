"""Check dictionary-to-circuit composition on small truth tables."""

import random


class Circuit:
    def __init__(self, variables):
        self.variables = variables
        self.gates = []

    def gate(self, op, a, b=0):
        wire = 2 + self.variables + len(self.gates)
        self.gates.append((op, a, b))
        return wire

    def mux(self, selector, low, high):
        if low == high:
            return low
        return self.gate("or", self.gate("and", self.gate("not", selector), low),
                         self.gate("and", selector, high))

    def lookup(self, values, inputs):
        if not inputs:
            return values[0]
        half = len(values) // 2
        low = self.lookup(values[:half], inputs[:-1])
        high = self.lookup(values[half:], inputs[:-1])
        return self.mux(inputs[-1], low, high)

    def evaluate(self, output, x):
        wires = [0, 1] + [(x >> i) & 1 for i in range(self.variables)]
        for op, a, b in self.gates:
            wires.append(1 ^ wires[a] if op == "not" else
                         wires[a] & wires[b] if op == "and" else wires[a] | wires[b])
        return wires[output]


def build_dictionary(words, k):
    m = len(words)
    a = (m - 1).bit_length()
    j = (k - 1).bit_length()
    dictionary = sorted(set(words))
    b = (len(dictionary) - 1).bit_length()
    index = {word: i for i, word in enumerate(dictionary)}
    circuit = Circuit(a + j)
    row_inputs = list(range(2, 2 + a))
    bit_inputs = list(range(2 + a, 2 + a + j))
    index_bits = [circuit.lookup([(index[w] >> bit) & 1 for w in words], row_inputs)
                  for bit in range(b)]
    values = dictionary + [0] * ((1 << b) - len(dictionary))
    word_bits = [circuit.lookup([(w >> bit) & 1 for w in values], index_bits)
                 for bit in range(k)]
    return circuit, circuit.lookup(word_bits, bit_inputs)


if __name__ == "__main__":
    rng = random.Random(42)
    checks = 0
    for m in (2, 4, 8, 16):
        for k in (2, 4, 8):
            for support in range(1, min(m, 1 << k) + 1):
                pool = rng.sample(range(1 << k), support)
                words = [rng.choice(pool) for _ in range(m)]
                circuit, output = build_dictionary(words, k)
                for row, word in enumerate(words):
                    for bit in range(k):
                        x = row | (bit << (m - 1).bit_length())
                        assert circuit.evaluate(output, x) == ((word >> bit) & 1)
                checks += 1
    print(f"{checks} dictionary circuits checked")
