-- Definiciones compartidas (Challenge y Solution importan SOLO este
-- archivo). Enunciado legible por humanos, cf. notes/01 y notes/09.
--
-- AVISO DE FIDELIDAD (auditoría, notes/11): `InNP` aquí exige solo
-- corrección (completitud + solidez) para un `Verifier` booleano y
-- una cota de certificado `p`; NO exige que el verificador corra en
-- tiempo polinómico. Con este enunciado, todo `L` es `InNP`
-- (`deterministic_implies_InNP`), así que `InNP` no captura NP.
-- La versión con el tiempo ligado a pasos de máquina está en
-- `MachineTimeDefs.InNP_machine` (y `InP` para P). No citar
-- `InNP` como si fuera NP sin esa precisión.

namespace PvsNP

/-- Instancia codificada como lista de bits (codificación fija, notes/01 §1). -/
abbrev Instance := List Bool

/-- Problema de decisión: predicado sobre instancias. -/
abbrev Language := Instance → Bool

/-- Cota polinómica de tiempo: n^k. -/
def polyBound (n k : Nat) : Nat := n ^ k

/-- Verificador: dada una instancia y un certificado, decide si lo acepta. -/
abbrev Verifier := Instance → List Bool → Bool

/-- L está en NP (definición por verificadores, notes/01 §4.2):
    completitud: si x ∈ L, existe certificado corto aceptado;
    solidez: si algún certificado es aceptado, entonces x ∈ L. -/
def InNP (L : Language) (V : Verifier) (p : Nat → Nat) : Prop :=
  (∀ x, L x = true → ∃ w : List Bool, w.length ≤ p x.length ∧ V x w = true)
  ∧ (∀ x w, V x w = true → L x = true)

end PvsNP
