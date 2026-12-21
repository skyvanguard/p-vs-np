"""Check the split-table communication argument on small circuits."""

from mcsp_prefix_check import functions_with_gates


def check_split(n, small, large):
    half_bits = 1 << (n - 1)
    mask = (1 << half_bits) - 1
    rows = {g: set() for g in small}
    for table in large:
        left, right = table & mask, table >> half_bits
        if left in small and right in small:
            rows[left].add(right)
    assert all(g in rows[g] for g in small)
    distinct = {frozenset(row) for row in rows.values()}
    groups = {}
    for row in rows.values():
        key = frozenset(row)
        groups[key] = groups.get(key, 0) + 1
    assert sum(c * c for c in groups.values()) <= len(large)
    assert len(distinct) * len(large) >= len(small) ** 2
    return len(distinct)


if __name__ == "__main__":
    for n in range(2, 5):
        small_levels = functions_with_gates(n - 1, 2)
        large_levels = functions_with_gates(n, 2)
        for s, (small, large) in enumerate(zip(small_levels, large_levels)):
            rows = check_split(n, small, large)
            print(f"n={n}, s={s}: |G|={len(small)}, |S|={len(large)}, rows={rows}")
