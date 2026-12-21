-- Solution: la misma afirmación que Challenge, demostrada sin sorry
-- y solo con los axiomas estándar de Lean.

import Formalization.Definitions

namespace PvsNP

theorem deterministic_implies_InNP (L : Language) :
    InNP L (fun x _ => L x) (fun _ => 0) := by
  constructor
  · intro x hx
    exact ⟨[], Nat.zero_le _, hx⟩
  · intro x _ h
    exact h

#print axioms deterministic_implies_InNP

end PvsNP
