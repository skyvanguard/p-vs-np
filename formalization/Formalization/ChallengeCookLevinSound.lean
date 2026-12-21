-- Sonoridad de Cook-Levin: de una asignacion satisfactoria
-- extraer una traza aceptante. Complementa encode_sat_of_acceptingTrace.

import Formalization.CookLevinDefs
import Formalization.SolutionCookLevin

import Formalization.SoundCookLevinDefs

namespace PvsNP

theorem encode_sat_iff_acceptingTrace {M : Machine} (hM : M.Valid) {input : List Symbol}
    (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat} :
    Satisfiable (encode M input T) ↔ AcceptingTrace M input T := by
  sorry

end PvsNP
