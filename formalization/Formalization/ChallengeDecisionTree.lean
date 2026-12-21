-- Cota inferior de arboles de decision para PARITY.
-- Teorema: si un arbol de decision calcula la paridad de una lista
-- de variables distintas, su profundidad es al menos el numero de
-- variables. Modelo restringido (no es P vs NP), primer escalon
-- formal hacia cotas inferiores de circuitos.

import Mathlib

import Formalization.CookLevinDefs

import Formalization.DecisionTreeDefs

namespace PvsNP

theorem depth_ge_length_of_parity {vars : List Nat} (hnd : vars.Nodup)
    {tree : DTree} (h : ∀ a, DTree.eval tree a = parityList vars a) :
    vars.length ≤ DTree.depth tree := by
  sorry

end PvsNP
