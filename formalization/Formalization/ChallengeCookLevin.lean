-- Cook-Levin: SAT es NP-completo. Formalizacion del nucleo
-- (notes/03 §2). Sin Mathlib: modelo de maquina abstracto con
-- cinta finita (las celdas fuera de la lista son el blanco 0),
-- cabezal en Nat con clamp a la izquierda, y transiciones
-- no deterministas como listas. La traza es una funcion
-- t ↦ configuracion. Esta ronda: definiciones, codificacion y
-- completitud (traza aceptante -> formula satisfacible).
-- Sonoridad (asignacion satisfactoria -> traza aceptante) en
-- la siguiente ronda.

import Formalization.SolutionSat3Sat

import Formalization.CookLevinDefs

namespace PvsNP

theorem encode_sat_of_acceptingTrace {M : Machine} (hM : M.Valid) {input : List Symbol}
    (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat}
    (htrace : AcceptingTrace M input T) :
    Satisfiable (encode M input T) := by
  sorry

end PvsNP
