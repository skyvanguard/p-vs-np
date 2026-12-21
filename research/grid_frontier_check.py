"""Comprueba la obstrucción de rejilla en cortes pequeños."""

from itertools import combinations, product


def grid_edges(m):
    return [(r * m + c, rr * m + cc)
            for r in range(m) for c in range(m)
            for rr, cc in ((r + 1, c), (r, c + 1))
            if rr < m and cc < m]


def induced_matching(edges, left):
    neighbors = {}
    for u, v in edges:
        neighbors.setdefault(u, set()).add(v)
        neighbors.setdefault(v, set()).add(u)
    crossing = [(u, v) if u in left else (v, u)
                for u, v in edges if (u in left) != (v in left)]
    remaining = crossing[:]
    chosen = []
    while remaining:
        u, v = remaining[0]
        chosen.append((u, v))
        forbidden = {u, v} | neighbors[u] | neighbors[v]
        remaining = [(a, b) for a, b in remaining
                     if a not in forbidden and b not in forbidden]
    return crossing, chosen


def main():
    for m in (2, 4):
        edges = grid_edges(m)
        for subset in combinations(range(m * m), m * m // 2):
            left = set(subset)
            crossing, matching = induced_matching(edges, left)
            assert 2 * len(crossing) >= m
            assert 32 * len(matching) >= len(crossing)
            h = len(matching)
            for bits in product(range(2), repeat=2 * h):
                values = [1] * (m * m)
                for i, (u, v) in enumerate(matching):
                    values[u], values[v] = bits[2 * i:2 * i + 2]
                actual = all(values[u] or values[v] for u, v in edges)
                expected = all(bits[2 * i] or bits[2 * i + 1] for i in range(h))
                assert actual == expected
    print("Correcto: cortes y residuos de las rejillas pequeñas.")


if __name__ == "__main__":
    main()
