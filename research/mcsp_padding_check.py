"""Check the circuit-size invariance of adding unused input variables."""
from mcsp_prefix_check import functions_with_gates


def lift(table, n, extra):
    return sum(((table >> (x & ((1 << n) - 1))) & 1) << x
               for x in range(1 << (n + extra)))


if __name__ == "__main__":
    original = functions_with_gates(2, 2)
    expanded = functions_with_gates(4, 2)
    for size in range(3):
        for table in range(16):
            assert (table in original[size]) == (lift(table, 2, 2) in expanded[size])
        print(f"size <= {size}: all 16 tables agree")
