-- Reduccion 3-SAT -> CLIQUE formalizada (Karp, 1972; notes/03 §3).
-- Sin Mathlib. Un vertice es (indice de clausula, posicion).
-- Hay arista entre dos vertices de clausulas distintas si sus
-- literales no son complementarios. Un clique que elige una
-- posicion por clausula corresponde a una asignacion satisfactoria.

import Formalization.SolutionSat3Sat

import Formalization.ThreeSatCliqueDefs
import Formalization.SolutionSat3Sat

namespace PvsNP

theorem litAt_eq {φ : List (List Lit)} {i p : Nat} (hi : i < φ.length)
    (hp : p < (φ[i]).length) : litAt φ (i, p) = some φ[i][p] := by
  simp [litAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hp]

/-- Dos literales son complementarios: misma variable, signo opuesto. -/
theorem not_complementary_of_both_true {a : Nat → Bool} {l₁ l₂ : Lit}
    (h1 : evalLit a l₁ = true) (h2 : evalLit a l₂ = true) :
    ¬ complementary l₁ l₂ := by
  rintro ⟨hv, hsign⟩
  by_cases hs : l₁.2 = true
  · have e1 : evalLit a l₁ = a l₁.1 := by simp [evalLit, hs]
    have h2sign : l₂.2 = false := by cases h : l₂.2 <;> simp_all
    have e2 : evalLit a l₂ = !a l₂.1 := by simp [evalLit, h2sign]
    rw [e1] at h1; rw [e2, ← hv] at h2
    have hfalse : a l₁.1 = false := by cases h : a l₁.1 <;> simp_all
    rw [hfalse] at h1; simp at h1
  · have hne : l₁.2 = false := by cases h : l₁.2 <;> simp_all
    have hs2 : l₂.2 = true := by
      cases h : l₂.2 <;> simp_all
    have e1 : evalLit a l₁ = !a l₁.1 := by simp [evalLit, hne]
    have e2 : evalLit a l₂ = a l₂.1 := by simp [evalLit, hs2]
    rw [e1] at h1; rw [e2, ← hv] at h2
    have hfalse : a l₁.1 = false := by cases h : a l₁.1 <;> simp_all
    rw [hfalse] at h2; simp at h2

theorem litAt_of_mem {φ : List (List Lit)} {i : Nat} {l : Lit}
    (h3 : IsExact3CNF φ) (hi : i < φ.length) (hl : l ∈ φ[i]) :
    ∃ p, p < 3 ∧ litAt φ (i, p) = some l := by
  obtain ⟨p, hp_lt, hp⟩ := List.mem_iff_getElem.mp hl
  refine ⟨p, ?_, ?_⟩
  · have hlen : (φ[i]).length = 3 := h3 _ (List.getElem_mem hi)
    omega
  · rw [litAt_eq hi (by
      have hlen : (φ[i]).length = 3 := h3 _ (List.getElem_mem hi); omega)]; rw [hp]

/-- Arista: vertices de clausulas distintas cuyos literales no son
    complementarios. -/
theorem clique_of_sat {φ : List (List Lit)} (h3 : IsExact3CNF φ)
    {a : Nat → Bool} (ha : evalFormula a φ = true) :
    ∃ f : Nat → Nat, (∀ i < φ.length, f i < 3) ∧ CliqueFn φ f := by
  have key : ∀ i, ∃ p, p < 3 ∧
      (i < φ.length → ∃ l, litAt φ (i, p) = some l ∧ evalLit a l = true) := by
    intro i
    by_cases hi : i < φ.length
    · have hclause : evalClause a φ[i] = true := by
        have hmem : φ[i] ∈ φ := List.getElem_mem hi
        exact evalFormula_true_forall ha _ hmem
      obtain ⟨l, hl, hval⟩ := evalClause_eq_true_iff.mp hclause
      obtain ⟨p, hp3, hlit⟩ := litAt_of_mem h3 hi hl
      exact ⟨p, hp3, fun _ => ⟨l, hlit, hval⟩⟩
    · exact ⟨0, by omega, fun h => absurd h hi⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp key
  refine ⟨f, fun i hi => (hf i).1, ?_⟩
  intro i j hi hj hij
  obtain ⟨-, hpi⟩ := hf i
  obtain ⟨-, hpj⟩ := hf j
  obtain ⟨l₁, hlit₁, hval₁⟩ := hpi hi
  obtain ⟨l₂, hlit₂, hval₂⟩ := hpj hj
  refine ⟨?_, hij, ?_⟩
  · rintro h
    exact hij (congrArg Prod.fst h)
  · intro l₁' l₂' hl₁ hl₂
    have e1 : l₁' = l₁ := Option.some.inj (hl₁.symm.trans hlit₁)
    have e2 : l₂' = l₂ := Option.some.inj (hl₂.symm.trans hlit₂)
    rw [e1, e2]
    exact not_complementary_of_both_true hval₁ hval₂

theorem chosenLiteral_true {φ : List (List Lit)} {f : Nat → Nat} {i : Nat}
    (hi : i < φ.length) (hbound : ∀ i < φ.length, f i < 3) (hclique : CliqueFn φ f)
    {l : Lit} (hlit : litAt φ (i, f i) = some l) :
    evalLit (chosenAssignment φ f) l = true := by
  by_cases hpos : l.2 = true
  · have hassign : chosenAssignment φ f l.1 = true := by
      unfold chosenAssignment
      rw [dif_pos]
      have hl : l = ⟨l.1, true⟩ := Prod.ext rfl hpos
      rw [hl] at hlit
      exact ⟨i, hi, ⟨l.1, true⟩, hlit⟩
    unfold evalLit; rw [hpos]; exact hassign
  · have hneg : l.2 = false := by cases h : l.2 <;> simp_all
    have hassign : chosenAssignment φ f l.1 = false := by
      unfold chosenAssignment
      rw [dif_neg]
      rintro ⟨i', hi', l', hl'⟩
      by_cases hEq : i' = i
      · subst hEq
        have h2 : (⟨l.1, true⟩ : Lit) = l := Option.some.inj (hl'.symm.trans hlit)
        rw [← h2] at hneg; simp at hneg
      · obtain ⟨-, -, hcomp⟩ := hclique i i' hi hi' (Ne.symm hEq)
        exact hcomp l ⟨l.1, true⟩ hlit hl' ⟨rfl, by simp [hneg]⟩
    unfold evalLit; rw [hneg]; simp [hassign]

theorem clique_imp_sat {φ : List (List Lit)} (h3 : IsExact3CNF φ)
    {f : Nat → Nat} (hbound : ∀ i < φ.length, f i < 3) (hclique : CliqueFn φ f) :
    evalFormula (chosenAssignment φ f) φ = true := by
  apply evalFormula_true_of_forall
  intro c hc
  obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
  rw [← hci]
  have hlen : (φ[i]).length = 3 := h3 _ (List.getElem_mem hi)
  have hp : f i < (φ[i]).length := by have := hbound i hi; omega
  have hlit : litAt φ (i, f i) = some φ[i][f i] := litAt_eq hi hp
  exact evalClause_true_of_exists_true
    ⟨φ[i][f i], List.getElem_mem hp, chosenLiteral_true hi hbound hclique hlit⟩

theorem sat_iff_clique {φ : List (List Lit)} (h3 : IsExact3CNF φ) :
    Satisfiable φ ↔ ∃ f : Nat → Nat, (∀ i < φ.length, f i < 3) ∧ CliqueFn φ f := by
  constructor
  · rintro ⟨a, ha⟩
    exact clique_of_sat h3 ha
  · rintro ⟨f, hb, hclique⟩
    exact ⟨chosenAssignment φ f, clique_imp_sat h3 hb hclique⟩

#print axioms sat_iff_clique

end PvsNP
