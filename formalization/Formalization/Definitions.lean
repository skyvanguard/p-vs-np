-- Definiciones compartidas (Challenge y Solution importan SOLO este
-- archivo). Enunciado legible por humanos, cf. notes/01 y notes/09.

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
