-- Reduccion 3-SAT -> CLIQUE formalizada (Karp, 1972; notes/03 §3).
-- Sin Mathlib. Un vertice es (indice de clausula, posicion).
-- Hay arista entre dos vertices de clausulas distintas si sus
-- literales no son complementarios. Un clique que elige una
-- posicion por clausula corresponde a una asignacion satisfactoria.

import Formalization.SolutionSat3Sat

namespace PvsNP

def IsExact3CNF (φ : List (List Lit)) : Prop := ∀ c ∈ φ, c.length = 3

/-- Vertice: (indice de clausula, posicion dentro de la clausula). -/
abbrev Vertex := Nat × Nat

/-- Literal situado en un vertice (none si el vertice no existe). -/
def litAt (φ : List (List Lit)) (v : Vertex) : Option Lit :=
  (φ[v.1]?).bind (fun c => c[v.2]?)

def complementary (l₁ l₂ : Lit) : Prop := l₁.1 = l₂.1 ∧ l₁.2 ≠ l₂.2

def Adjacent (φ : List (List Lit)) (u v : Vertex) : Prop :=
  u ≠ v ∧ u.1 ≠ v.1 ∧ ∀ l₁ l₂, litAt φ u = some l₁ → litAt φ v = some l₂ →
    ¬ complementary l₁ l₂

/-- Clique por funcion: f elige una posicion por clausula y toda
    pareja de vertices elegidos de clausulas distintas es adyacente. -/
def CliqueFn (φ : List (List Lit)) (f : Nat → Nat) : Prop :=
  ∀ i j, i < φ.length → j < φ.length → i ≠ j → Adjacent φ (i, f i) (j, f j)

attribute [instance 100] Classical.propDecidable
/-- Asignacion elegida: una variable vale true si aparece como literal
    positivo en alguna posicion elegida por f. -/
noncomputable def chosenAssignment (φ : List (List Lit)) (f : Nat → Nat) (v : Nat) : Bool :=
  if h : ∃ i, i < φ.length ∧ ∃ l : Lit, litAt φ (i, f i) = some (⟨v, true⟩ : Lit) then true else false

end PvsNP
