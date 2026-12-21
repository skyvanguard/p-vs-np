-- Reduccion 3-SAT -> CLIQUE formalizada (Karp, 1972; notes/03 §3).
-- Sin Mathlib. Un vertice es (indice de clausula, posicion).
-- Hay arista entre dos vertices de clausulas distintas si sus
-- literales no son complementarios. Un clique que elige una
-- posicion por clausula corresponde a una asignacion satisfactoria.

import Formalization.SolutionSat3Sat

import Formalization.ThreeSatCliqueDefs

namespace PvsNP

theorem sat_iff_clique {φ : List (List Lit)} (h3 : IsExact3CNF φ) :
    Satisfiable φ ↔ ∃ f : Nat → Nat, (∀ i < φ.length, f i < 3) ∧ CliqueFn φ f := by
  sorry

end PvsNP
