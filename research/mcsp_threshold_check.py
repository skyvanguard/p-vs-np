"""Check the intermediate-size obstruction on all 3-variable tables."""
from itertools import permutations
from mcsp_prefix_check import functions_with_gates


def permute_inputs(table, n, permutation):
    out = 0
    for x in range(1 << n):
        y = sum(((x >> permutation[i]) & 1) << i for i in range(n))
        out |= ((table >> y) & 1) << x
    return out


if __name__ == "__main__":
    levels = functions_with_gates(3, 3)
    intermediate = levels[2] - levels[1]
    assert intermediate
    checks = 0
    for table in intermediate:
        for permutation in permutations(range(3)):
            transformed = permute_inputs(table, 3, permutation)
            assert transformed in levels[2]
            assert transformed in levels[3]
            checks += 1
    print(f"{len(intermediate)} intermediate tables; {checks} permutations checked")
