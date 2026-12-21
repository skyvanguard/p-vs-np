#!/usr/bin/env python3
"""Experimento fundacional P vs NP: enumeracion exhaustiva vs. DPLL en 3-SAT aleatorio.

Solo biblioteca estandar. NO es una prueba de nada sobre P vs NP:
mide el comportamiento de dos algoritmos concretos en instancias
aleatorias pequenas. Ver experiments/README.md y PLAN.md (Fase 4).

Uso:
    python3 experiments/sat_experiment.py [--n-max 20] [--trials 10] [--seed 42]
"""
import argparse
import csv
import random
import sys
import time
from pathlib import Path


def random_3sat(rng: random.Random, n: int, m: int):
    """Genera una formula 3-SAT aleatoria: m clausulas de 3 literales
    con variables distintas por clausula y signo aleatorio."""
    formula = []
    for _ in range(m):
        vars_ = rng.sample(range(1, n + 1), 3)
        formula.append([v if rng.random() < 0.5 else -v for v in vars_])
    return formula


def satisfies(formula, assignment):
    """assignment: dict var(1-indexed) -> bool. True si toda clausula
    tiene al menos un literal verdadero."""
    for clause in formula:
        if not any(assignment.get(abs(lit), False) == (lit > 0) for lit in clause):
            return False
    return True


def brute_force(formula, n):
    """Enumeracion exhaustiva sobre las 2^n asignaciones.
    Devuelve (asignacion o None, numero de asignaciones comprobadas)."""
    checked = 0
    for mask in range(1 << n):
        checked += 1
        assignment = {v: bool(mask >> (v - 1) & 1) for v in range(1, n + 1)}
        if satisfies(formula, assignment):
            return assignment, checked
    return None, checked


def _simplify(formula, assignment):
    """Simplifica formula segun assignment.
    Devuelve (formula_simplificada, conflicto: bool).
    Una clausula queda satisfecha si algun literal es verdadero;
    si un literal es falso, se elimina de la clausula."""
    simplified = []
    for clause in formula:
        if any(abs(lit) in assignment and assignment[abs(lit)] == (lit > 0)
               for lit in clause):
            continue  # clausula satisfecha
        reduced = [lit for lit in clause
                   if not (abs(lit) in assignment and assignment[abs(lit)] != (lit > 0))]
        if not reduced:
            return None, True  # clausula vacia: conflicto
        simplified.append(reduced)
    return simplified, False


def _propagate(formula, assignment, stats):
    """Propaga unidades hasta fijpoint. Devuelve (formula, assignment, conflicto)."""
    while True:
        formula, conflict = _simplify(formula, assignment)
        if conflict:
            return None, assignment, True
        units = [clause[0] for clause in formula if len(clause) == 1]
        if not units:
            return formula, assignment, False
        for lit in units:
            var = abs(lit)
            if var not in assignment:
                assignment[var] = lit > 0
                stats["propagations"] += 1


def _dpll(formula, assignment, stats):
    stats["nodes"] += 1
    formula, assignment, conflict = _propagate(formula, assignment, stats)
    if conflict:
        return None
    if not formula:
        return dict(assignment)
    # Heuristica: variable no asignada mas frecuente en la formula.
    counts = {}
    for clause in formula:
        for lit in clause:
            if abs(lit) not in assignment:
                counts[abs(lit)] = counts.get(abs(lit), 0) + 1
    var = max(counts, key=lambda v: counts[v])
    for value in (True, False):
        stats["decisions"] += 1
        trial = dict(assignment)
        trial[var] = value
        result = _dpll(formula, trial, stats)
        if result is not None:
            return result
    return None


def dpll(formula):
    """Devuelve (asignacion o None, estadisticas)."""
    stats = {"nodes": 0, "decisions": 0, "propagations": 0}
    result = _dpll([list(c) for c in formula], {}, stats)
    return result, stats


def run_self_checks():
    # Instancias conocidas.
    assert brute_force([[1, 2], [-1, 2]], 2)[0] is not None
    assert brute_force([[1], [-1]], 1)[0] is None
    assert dpll([[1, 2], [-1, 2]])[0] is not None
    assert dpll([[1], [-1]])[0] is None
    # Concordancia fuerza bruta vs. DPLL en aleatorias pequenas.
    rng = random.Random(12345)
    for _ in range(200):
        n = rng.randint(3, 8)
        m = rng.randint(1, 20)
        formula = random_3sat(rng, n, m)
        bf_sat = brute_force(formula, n)[0] is not None
        dpll_sat = dpll(formula)[0] is not None
        assert bf_sat == dpll_sat, (formula, bf_sat, dpll_sat)
    print("autocomprobaciones OK (instancias conocidas + 200 aleatorias)", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description="Enumeracion vs. DPLL en 3-SAT aleatorio")
    parser.add_argument("--n-max", type=int, default=20)
    parser.add_argument("--trials", type=int, default=10)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--ratios", type=str, default="3.0,4.26,5.5",
                        help="densidades m/n separadas por comas")
    args = parser.parse_args()

    run_self_checks()
    rng = random.Random(args.seed)
    ratios = [float(r) for r in args.ratios.split(",") if r.strip()]
    rows = []
    print(f"{'n':>3} {'m/n':>5} {'trial':>5} {'SAT?':>5} "
          f"{'BF_checked':>10} {'BF_ms':>7} {'DPLL_nodes':>10} {'DPLL_dec':>9} {'DPLL_ms':>7}")
    for n in range(5, args.n_max + 1):
        for ratio in ratios:
            m = max(1, round(ratio * n))
            for trial in range(args.trials):
                formula = random_3sat(rng, n, m)

                t0 = time.perf_counter()
                bf_assignment, bf_checked = brute_force(formula, n)
                bf_ms = (time.perf_counter() - t0) * 1000.0

                t0 = time.perf_counter()
                dpll_assignment, stats = dpll(formula)
                dpll_ms = (time.perf_counter() - t0) * 1000.0

                # Invariante de correccion en cada instancia medida.
                assert (bf_assignment is None) == (dpll_assignment is None)

                rows.append({
                    "n": n, "ratio": ratio, "m": m, "trial": trial,
                    "satisfiable": bf_assignment is not None,
                    "bf_checked": bf_checked, "bf_ms": round(bf_ms, 3),
                    "dpll_nodes": stats["nodes"], "dpll_decisions": stats["decisions"],
                    "dpll_propagations": stats["propagations"],
                    "dpll_ms": round(dpll_ms, 3),
                })
                print(f"{n:>3} {ratio:>5} {trial:>5} "
                      f"{str(bf_assignment is not None):>5} "
                      f"{bf_checked:>10} {bf_ms:>7.1f} "
                      f"{stats['nodes']:>10} {stats['decisions']:>9} {dpll_ms:>7.1f}")

    out = Path(__file__).resolve().parent.parent / "data" / "sat_scaling.csv"
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)
    print(f"\nResultados guardados en {out} ({len(rows)} filas)")
    print("AVISO: tamaños pequeños; no extrapolar a cotas asintóticas (ver README).")


if __name__ == "__main__":
    main()
