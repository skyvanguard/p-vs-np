-- Sonoridad de Cook-Levin: de una asignacion satisfactoria
-- extraer una traza aceptante. Complementa encode_sat_of_acceptingTrace.

import Formalization.CookLevinDefs
import Formalization.SolutionCookLevin

namespace PvsNP

def NP_Language (L : List Symbol → Prop) : Prop :=
  ∃ (M : Machine) (Tbound : Nat → Nat), M.Valid ∧ (∃ k, ∀ n, Tbound n ≤ (n + 1) ^ k) ∧
    ∀ input, (∀ s ∈ input, s ∈ M.symbols) →
      (L input ↔ AcceptingTrace M input (Tbound input.length))

end PvsNP
