"""Check the cube boundary inequality on small MCSP instances."""

from mcsp_prefix_check import functions_with_gates


def check_boundary(n, tables):
    width = 1 << n
    internal = sum(
        (table ^ (1 << bit)) in tables
        for table in tables
        for bit in range(width)
    )
    # internal counts each internal edge twice. Use integer arithmetic.
    assert 1 << internal <= len(tables) ** len(tables)
    sensitivities = [
        sum((table ^ (1 << bit)) not in tables for bit in range(width))
        for table in tables
    ]
    assert sum(sensitivities) == width * len(tables) - internal
    return max(sensitivities), sum(sensitivities) / len(tables)


if __name__ == "__main__":
    for size, tables in enumerate(functions_with_gates(3, 3)):
        maximum, average = check_boundary(3, tables)
        print(f"size <= {size}: max sensitivity={maximum}, mean={average:.3f}")
