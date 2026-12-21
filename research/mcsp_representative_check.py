"""Check streaming MCSP with exhaustive representative replacement."""

from mcsp_prefix_check import functions_with_gates


def circuits(n, limit):
    """Yield circuits as gate tuples and an output wire index."""
    def extend(gates):
        wires = n + 2 + len(gates)
        for output in range(wires):
            yield gates, output
        if len(gates) == limit:
            return
        for a in range(wires):
            yield from extend(gates + (("not", a, a),))
            for b in range(a, wires):
                for op in ("and", "or"):
                    yield from extend(gates + ((op, a, b),))

    yield from extend(())


def evaluate(circuit, n, index):
    gates, output = circuit
    wires = [0, 1] + [(index >> bit) & 1 for bit in range(n)]
    for op, a, b in gates:
        if op == "not":
            wires.append(1 ^ wires[a])
        elif op == "and":
            wires.append(wires[a] & wires[b])
        else:
            wires.append(wires[a] | wires[b])
    return wires[output]


def decide_stream(bits, n, limit):
    """Decide a promised stream of exactly 2**n bits."""
    representative = ((), 0)
    for position, value in enumerate(bits):
        for candidate in circuits(n, limit):
            if evaluate(candidate, n, position) != value:
                continue
            if all(evaluate(candidate, n, i) == evaluate(representative, n, i)
                   for i in range(position)):
                representative = candidate
                break
        else:
            return False
    return True


if __name__ == "__main__":
    checks = 0
    for n in (2, 3):
        for limit, tables in enumerate(functions_with_gates(n, 2)):
            for table in range(1 << (1 << n)):
                bits = ((table >> i) & 1 for i in range(1 << n))
                assert decide_stream(bits, n, limit) == (table in tables)
                checks += 1
    print(f"{checks} streaming decisions agree with direct enumeration")
