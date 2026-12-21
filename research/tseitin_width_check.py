"""Finite checks for the Tseitin width argument. Standard library only."""
from itertools import combinations, product


def graph_edges(n, pairs):
    edges = sorted({tuple(sorted(pair)) for pair in pairs})
    assert all(0 <= u < v < n for u, v in edges)
    return edges


def consistent(rows):
    """Solve XOR equations (bit mask, right-hand bit) by elimination."""
    pivots = {}
    for mask, rhs in rows:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = (mask, rhs)
                break
            old_mask, old_rhs = pivots[pivot]
            mask ^= old_mask
            rhs ^= old_rhs
        else:
            if rhs:
                return False
    return True


def vertex_masks(n, edges):
    return [sum(1 << i for i, edge in enumerate(edges) if v in edge)
            for v in range(n)]


def middle_cut(n, edges):
    return min(sum(bool(mask & (1 << u)) != bool(mask & (1 << v))
                   for u, v in edges)
               for mask in range(1 << n)
               if n <= 3 * mask.bit_count() <= 2 * n)


def tseitin_clauses(n, edges):
    clauses = set()
    for v, mask in enumerate(vertex_masks(n, edges)):
        variables = [i + 1 for i in range(len(edges)) if mask & (1 << i)]
        for bits in product((0, 1), repeat=len(variables)):
            if sum(bits) % 2 != int(v == 0):
                clauses.add(frozenset(-var if bit else var
                                      for var, bit in zip(variables, bits)))
    return clauses


def refutable_in_width(axioms, width):
    """Saturate binary resolution, retaining clauses of width <= width."""
    clauses = {c for c in axioms if len(c) <= width}
    while frozenset() not in clauses:
        new = set()
        for a, b in combinations(clauses, 2):
            for lit in a:
                if -lit not in b:
                    continue
                resolvent = (a - {lit}) | (b - {-lit})
                if len(resolvent) <= width and not any(-x in resolvent for x in resolvent):
                    new.add(resolvent)
        new -= clauses
        if not new:
            return False
        clauses.update(new)
    return True


def main():
    k4 = graph_edges(4, combinations(range(4), 2))
    cube = graph_edges(8, ((v, v ^ (1 << b)) for v in range(8) for b in range(3)))
    petersen = graph_edges(10, [(i, (i + 1) % 5) for i in range(5)]
                           + [(i, i + 5) for i in range(5)]
                           + [(i + 5, (i + 2) % 5 + 5) for i in range(5)])
    for name, n, edges in [("K4", 4, k4), ("cube", 8, cube), ("Petersen", 10, petersen)]:
        masks = vertex_masks(n, edges)
        rows = [(masks[v], int(v == 0)) for v in range(n)]
        assert not consistent(rows)
        assert all(consistent(rows[:v] + rows[v + 1:]) for v in range(n))
        h = middle_cut(n, edges)
        print(f"{name}: vertices={n}, edges={len(edges)}, middle_cut={h}")
    axioms = tseitin_clauses(4, k4)
    for width in (3, 4):
        print(f"K4 width {width}: refutable={refutable_in_width(axioms, width)}")


if __name__ == "__main__":
    main()
