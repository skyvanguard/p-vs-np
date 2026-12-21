-- Lema auxiliar sin Mathlib (antes en Basic.lean; las definiciones
-- viven ahora en Formalization.Definitions).

import Formalization.Definitions

namespace PvsNP

theorem polyBound_zero (n : Nat) : polyBound n 0 = 1 := rfl

theorem polyBound_one (n : Nat) : polyBound n 1 = n := by simp [polyBound]

theorem polyBound_two : polyBound 2 2 = 4 := rfl

#print axioms polyBound_two

end PvsNP
