"""Finite analogue of the conditional streaming merge algorithm for MCSP."""
from mcsp_prefix_check import functions_with_gates


def decide_stream(table, n, circuits):
    """Use exhaustive search as a stand-in for the conditional merge solver."""
    length = 1 << n
    stack = []
    for position in range(length):
        bit = (table >> position) & 1
        # Constants are allowed as zero-gate circuits.
        summary = (1 << length) - 1 if bit else 0
        stack.append((position, 1, summary))
        while len(stack) >= 2 and stack[-1][1] == stack[-2][1]:
            right_start, width, right = stack.pop()
            left_start, _, left = stack.pop()
            assert right_start == left_start + width
            interval_mask = ((1 << (2 * width)) - 1) << left_start
            target = (left & (((1 << width) - 1) << left_start))
            target |= right & (((1 << width) - 1) << right_start)
            merged = next((c for c in circuits if c & interval_mask == target), None)
            if merged is None:
                return False
            stack.append((left_start, 2 * width, merged))
    assert len(stack) == 1 and stack[0][1] == length
    return True


if __name__ == "__main__":
    for size, tables in enumerate(functions_with_gates(3, 3)):
        circuits = sorted(tables)
        for table in range(256):
            assert decide_stream(table, 3, circuits) == (table in tables)
        print(f"size <= {size}: all 256 tables agree")
