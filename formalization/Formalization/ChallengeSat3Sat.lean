-- Reduccion SAT -> 3-SAT formalizada (notes/03 §3). Sin Mathlib:
-- solo listas y logica. Construccion por cadena con variables
-- auxiliares: (a | b | z1), (¬z1 | c | z2), ..., (¬zk | x | y).
-- splitClauseAux recursa sobre un combustible (fuel = longitud de
-- la clausula) para que las ecuaciones sean desplegables.
-- Teorema principal: sat_iff_3cnf (al final del archivo).

import Formalization.Sat3SatDefs

namespace PvsNP

theorem sat_iff_3cnf (φ : List (List Lit)) :
    Satisfiable φ ↔ ∃ f, (∀ l ∈ φ.flatten, l.1 < f) ∧
      Is3CNF (reduceFormula φ f).1 ∧ Satisfiable (reduceFormula φ f).1 := by
  sorry

end PvsNP
