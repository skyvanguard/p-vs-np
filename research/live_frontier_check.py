"""Comprueba una simulación finita por valores vivos de un circuito acíclico."""

from itertools import product


def evaluate_gate(operation, values):
    if operation == "not":
        return 1 - values[0]
    if operation == "and":
        return int(all(values))
    if operation == "xor":
        return sum(values) % 2
    raise ValueError(operation)


def frontiers(nodes):
    last_use = list(range(len(nodes)))
    for index, (operation, args) in enumerate(nodes):
        if operation != "input":
            for parent in args:
                assert parent < index
                last_use[parent] = index
    last_use[-1] = len(nodes)
    return [tuple(j for j in range(cut) if last_use[j] >= cut)
            for cut in range(len(nodes) + 1)]


def simulate(nodes, assignment):
    live = frontiers(nodes)
    state = ()
    for index, (operation, args) in enumerate(nodes):
        values = dict(zip(live[index], state))
        if operation == "input":
            values[index] = assignment[args]
        else:
            values[index] = evaluate_gate(operation, [values[j] for j in args])
        state = tuple(values[j] for j in live[index + 1])
        assert len(state) <= max(map(len, live))
    return dict(zip(live[-1], state))[len(nodes) - 1]


def main():
    nodes = [("input", 2), ("input", 0), ("xor", (0, 1)),
             ("input", 3), ("not", (0,)), ("input", 1),
             ("and", (2, 3, 4)), ("xor", (5, 6))]
    for bits in product(range(2), repeat=4):
        expected = bits[1] ^ ((bits[2] ^ bits[0]) & bits[3] & (1 - bits[2]))
        assert simulate(nodes, bits) == expected
    print("Correcto: simulación por frontera en las 16 entradas.")


if __name__ == "__main__":
    main()
