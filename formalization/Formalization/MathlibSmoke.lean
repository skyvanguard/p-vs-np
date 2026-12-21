module

-- Smoke test de Mathlib (Fase 0.5): prueba que el stack completo
-- (Mathlib + tácticas + análisis) compila contra el caché precompilado.
-- No es un resultado de P vs NP; habilita ETH (límite, o(n)) y VP/VNP
-- (polinomios) en la Fase 1.

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PvsNP

theorem smoke_two_mul_two : (2 : ℝ) * 2 = 4 := by norm_num

theorem smoke_log_exp (x : ℝ) : Real.log (Real.exp x) = x := Real.log_exp x

#print axioms smoke_two_mul_two
#print axioms smoke_log_exp

end PvsNP
