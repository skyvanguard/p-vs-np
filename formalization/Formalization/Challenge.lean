-- Challenge: enunciado sin prueba (sorry intencional, es el archivo
-- de confianza). Nada en la biblioteca lo importa; el comparator lo
-- contrasta con Formalization.Solution. Importa solo Definitions.

import Formalization.Definitions

namespace PvsNP

/-- P ⊆ NP en forma verificador: un lenguaje decidido por sí mismo
    es su propio verificador, con certificado vacío. (notes/01 §6) -/
theorem deterministic_implies_InNP (L : Language) :
    InNP L (fun x _ => L x) (fun _ => 0) := by
  sorry

end PvsNP
