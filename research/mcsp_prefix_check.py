"""Enumerate small Boolean circuits and check the split-table MCSP protocol."""
from math import ceil, log2


def functions_with_gates(n, limit):
    """Return sets of truth tables achievable with at most k gates."""
    width = 1 << n
    mask = (1 << width) - 1
    inputs = frozenset([0, mask] + [
        sum(((row >> col) & 1) << row for row in range(width))
        for col in range(n)
    ])
    states = {inputs}
    reachable = set(inputs)
    levels = [set(reachable)]
    for _ in range(limit):
        following = set()
        for state in states:
            gates = {mask ^ a for a in state}
            gates.update(a & b for a in state for b in state)
            gates.update(a | b for a in state for b in state)
            for gate in gates - state:
                following.add(state | {gate})
        for state in following:
            reachable.update(state)
        levels.append(set(reachable))
        states = following
    return levels


def check_protocol(n, tables, split):
    """Check all possible tables against the one-message prefix protocol."""
    prefix_mask = (1 << split) - 1
    prefixes = sorted({table & prefix_mask for table in tables})
    index = {prefix: i + 1 for i, prefix in enumerate(prefixes)}
    for table in range(1 << (1 << n)):
        prefix = table & prefix_mask
        message = index.get(prefix, 0)
        if message == 0:
            answer = False
        else:
            reconstructed = (table & ~prefix_mask) | prefixes[message - 1]
            answer = reconstructed in tables
        assert answer == (table in tables)
    return len(prefixes), ceil(log2(len(prefixes) + 1))


if __name__ == "__main__":
    for k, tables in enumerate(functions_with_gates(3, 3)):
        prefixes, bits = check_protocol(3, tables, 4)
        print(f"gates <= {k}: {len(tables)}/256 tables, "
              f"{prefixes} prefixes, {bits} message bits")
