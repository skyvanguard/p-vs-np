-- Reduccion SAT -> 3-SAT formalizada (notes/03 §3). Sin Mathlib:
-- solo listas y logica. Construccion por cadena con variables
-- auxiliares: (a | b | z1), (¬z1 | c | z2), ..., (¬zk | x | y).
-- splitClauseAux recursa sobre un combustible (fuel = longitud de
-- la clausula) para que las ecuaciones sean desplegables.
-- Teorema principal: sat_iff_3cnf (al final del archivo).

import Formalization.Sat3SatDefs

namespace PvsNP

theorem evalClause_false_of_forall_false {a : Nat → Bool} {c : List Lit}
    (h : ∀ l ∈ c, evalLit a l = false) : evalClause a c = false := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
      have h1 : evalLit a l = false := h l (by simp)
      have h2 : evalClause a cs = false := ih (fun m hm => h m (by simp [hm]))
      show (evalLit a l || evalClause a cs) = false
      rw [h1, h2]; simp

theorem evalClause_true_of_exists_true {a : Nat → Bool} {c : List Lit}
    (h : ∃ l ∈ c, evalLit a l = true) : evalClause a c = true := by
  obtain ⟨l, hl, hval⟩ := h
  induction c with
  | nil => simp at hl
  | cons x xs ih =>
      rcases List.mem_cons.mp hl with rfl | hmem
      · show (evalLit a l || evalClause a xs) = true
        rw [hval]; simp
      · show (evalLit a x || evalClause a xs) = true
        rw [ih hmem]; simp

theorem evalClause_eq_true_iff {a : Nat → Bool} {c : List Lit} :
    evalClause a c = true ↔ ∃ l ∈ c, evalLit a l = true := by
  refine ⟨?_, evalClause_true_of_exists_true⟩
  intro h
  by_cases hcon : ∃ l ∈ c, evalLit a l = true
  · exact hcon
  · exfalso
    have hall : ∀ l ∈ c, evalLit a l = false := by
      intro l hl
      cases hv : evalLit a l with
      | true => exact absurd ⟨l, hl, hv⟩ hcon
      | false => rfl
    exact absurd (evalClause_false_of_forall_false hall) (by simp [h])

theorem evalFormula_true_of_forall {a : Nat → Bool} {φ : List (List Lit)}
    (h : ∀ c ∈ φ, evalClause a c = true) : evalFormula a φ = true := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      have h1 : evalClause a c = true := h c (by simp)
      have h2 : evalFormula a cs = true := ih (fun d hd => h d (by simp [hd]))
      show (evalClause a c && evalFormula a cs) = true
      rw [h1, h2]; simp

theorem evalFormula_true_forall {a : Nat → Bool} {φ : List (List Lit)}
    (h : evalFormula a φ = true) : ∀ c ∈ φ, evalClause a c = true := by
  induction φ with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
      have h1 : (evalClause a c && evalFormula a cs) = true := h
      rw [Bool.and_eq_true] at h1
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact h1.1
      · exact ih h1.2 d hmem

theorem evalFormula_append {a : Nat → Bool} (φ₁ φ₂ : List (List Lit)) :
    evalFormula a (φ₁ ++ φ₂) = (evalFormula a φ₁ && evalFormula a φ₂) := by
  induction φ₁ with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append]
      show (evalClause a c && evalFormula a (cs ++ φ₂)) =
        ((evalClause a c && evalFormula a cs) && evalFormula a φ₂)
      rw [ih]
      exact (Bool.and_assoc _ _ _).symm

/-- Expansion de una clausula por cadena, con combustible fuel.
    Devuelve (clausulas de longitud <= 3, siguiente variable fresca). -/
theorem splitClauseAux_fresh_ge : ∀ (fuel : Nat) (c : List Lit) (f : Nat),
    c.length ≤ fuel → f ≤ (splitClauseAux fuel c f).2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro c f hlen
      cases c with
      | nil => simp [splitClauseAux]
      | cons l cs => simp at hlen
  | succ fuel ih =>
      intro c f hlen
      cases c with
      | nil => simp [splitClauseAux]
      | cons l cs =>
          cases cs with
          | nil => simp [splitClauseAux]
          | cons l₂ cs₂ =>
              cases cs₂ with
              | nil => simp [splitClauseAux]
              | cons l₃ rest =>
                  cases rest with
                  | nil => simp [splitClauseAux]
                  | cons d rest' =>
                      have hge := ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) (by
                        simp only [List.length_cons] at hlen ⊢; omega)
                      have heq : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).2
                          = (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).2 := by
                        simp [splitClauseAux]
                      omega

theorem splitClauseAux_all_len_le_three : ∀ (fuel : Nat) (c : List Lit) (f : Nat),
    c.length ≤ fuel → ∀ cl ∈ (splitClauseAux fuel c f).1, cl.length ≤ 3 := by
  intro fuel
  induction fuel with
  | zero =>
      intro c f hlen
      cases c with
      | nil => intro cl hcl; simp [splitClauseAux] at hcl; simp [hcl]
      | cons l cs => simp at hlen
  | succ fuel ih =>
      intro c f hlen cl hcl
      cases c with
      | nil => simp [splitClauseAux] at hcl; simp [hcl]
      | cons l cs =>
          cases cs with
          | nil =>
              simp only [splitClauseAux] at hcl
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
              rcases hcl with rfl | rfl | rfl | rfl <;> simp
          | cons l₂ cs₂ =>
              cases cs₂ with
              | nil =>
                  simp only [splitClauseAux] at hcl
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
                  rcases hcl with rfl | rfl <;> simp
              | cons l₃ rest =>
                  cases rest with
                  | nil =>
                      simp only [splitClauseAux, List.mem_singleton] at hcl
                      rw [hcl]; simp
                  | cons d rest' =>
                      have heq : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).1
                          = [l, l₂, ⟨f, true⟩] ::
                            (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 := by
                        simp [splitClauseAux]
                      rw [heq] at hcl
                      rcases List.mem_cons.mp hcl with rfl | hmem
                      · simp
                      · exact ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) (by
                          simp only [List.length_cons] at hlen ⊢; omega) _ hmem

theorem splitClauseAux_sat_forward : ∀ (fuel : Nat) (c : List Lit) (f : Nat) (a : Nat → Bool),
    c.length ≤ fuel → (∀ l ∈ c, l.1 < f) → evalClause a c = true →
    ∃ a', (∀ v, v < f → a' v = a v) ∧ evalFormula a' (splitClauseAux fuel c f).1 = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro c f a hlen _ hs
      cases c with
      | nil => simp [evalClause] at hs
      | cons l cs => simp at hlen
  | succ fuel ih =>
      intro c f a hlen hfresh hs
      cases c with
      | nil => simp [evalClause] at hs
      | cons l cs =>
          cases cs with
          | nil =>
              obtain ⟨l', hmem, hval⟩ := evalClause_eq_true_iff.mp hs
              rw [List.mem_singleton] at hmem; subst hmem
              refine ⟨a, fun _ _ => rfl, ?_⟩
              apply evalFormula_true_of_forall
              intro cl hcl
              simp only [splitClauseAux] at hcl
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
              rcases hcl with rfl | rfl | rfl | rfl <;>
                exact evalClause_true_of_exists_true ⟨l', by simp, hval⟩
          | cons l₂ cs₂ =>
              cases cs₂ with
              | nil =>
                  obtain ⟨m, hm, hmval⟩ := evalClause_eq_true_iff.mp hs
                  refine ⟨a, fun _ _ => rfl, ?_⟩
                  apply evalFormula_true_of_forall
                  intro cl hcl
                  simp only [splitClauseAux] at hcl
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
                  rcases hcl with rfl | rfl <;>
                    exact evalClause_true_of_exists_true ⟨m, by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢; rcases hm with rfl | rfl <;> simp, hmval⟩
              | cons l₃ rest =>
                  cases rest with
                  | nil =>
                      refine ⟨a, fun _ _ => rfl, ?_⟩
                      apply evalFormula_true_of_forall
                      intro cl hcl
                      simp only [splitClauseAux] at hcl
                      rw [List.mem_singleton] at hcl
                      rw [hcl]; exact hs
                  | cons d rest' =>
                      by_cases ha : evalLit a l = true
                      · -- z := false; el primer literal ya satisface
                        let a₁ : Nat → Bool := fun v => if v = f then false else a v
                        have hrest_sat : evalClause a₁ (⟨f, false⟩ :: l₃ :: d :: rest') = true :=
                          evalClause_true_of_exists_true ⟨⟨f, false⟩, by simp, by
                            simp [evalLit, a₁]⟩
                        have hfresh_rest : ∀ m ∈ (⟨f, false⟩ :: l₃ :: d :: rest'), m.1 < f + 1 := by
                          intro m hm
                          rcases List.mem_cons.mp hm with rfl | hmem
                          · omega
                          · have hlt : m.1 < f := by
                              apply hfresh
                              simp only [List.mem_cons] at hmem ⊢
                              rcases hmem with rfl | rfl | hmem
                              · simp
                              · simp
                              · simp [hmem]
                            omega
                        obtain ⟨a', ha'_ext, ha'_form⟩ := ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) a₁ (by
                          simp only [List.length_cons] at hlen ⊢; omega) hfresh_rest hrest_sat
                        refine ⟨a', ?_, ?_⟩
                        · intro v hv
                          rw [ha'_ext v (by omega)]
                          show (if v = f then false else a v) = a v; rw [if_neg (by omega)]
                        · have heq : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).1
                              = [l, l₂, ⟨f, true⟩] ::
                                (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 := by
                            simp [splitClauseAux]
                          rw [heq]
                          show (evalClause a' [l, l₂, ⟨f, true⟩] &&
                            evalFormula a' (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1) = true
                          have hfirst : evalClause a' [l, l₂, ⟨f, true⟩] = true := by
                            apply evalClause_true_of_exists_true
                            refine ⟨l, by simp, ?_⟩
                            have hlit : evalLit a' l = evalLit a l := by
                              unfold evalLit
                              rw [ha'_ext l.1 (by have := hfresh l (by simp); omega)]
                              show (if l.2 then (if l.1 = f then false else a l.1) else !(if l.1 = f then false else a l.1)) = (if l.2 then a l.1 else !a l.1)
                              rw [if_neg (show l.1 ≠ f from by intro h; have hlt : f < f := h ▸ hfresh l (by simp); omega)]
                            rw [hlit]; exact ha
                          rw [hfirst, ha'_form]; simp
                      · by_cases hb : evalLit a l₂ = true
                        · -- z := false; el segundo literal ya satisface
                          let a₁ : Nat → Bool := fun v => if v = f then false else a v
                          have hrest_sat : evalClause a₁ (⟨f, false⟩ :: l₃ :: d :: rest') = true :=
                            evalClause_true_of_exists_true ⟨⟨f, false⟩, by simp, by
                              simp [evalLit, a₁]⟩
                          have hfresh_rest : ∀ m ∈ (⟨f, false⟩ :: l₃ :: d :: rest'), m.1 < f + 1 := by
                            intro m hm
                            rcases List.mem_cons.mp hm with rfl | hmem
                            · omega
                            · have hlt : m.1 < f := by
                                apply hfresh
                                simp only [List.mem_cons] at hmem ⊢
                                rcases hmem with rfl | rfl | hmem
                                · simp
                                · simp
                                · simp [hmem]
                              omega
                          obtain ⟨a', ha'_ext, ha'_form⟩ := ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) a₁ (by
                            simp only [List.length_cons] at hlen ⊢; omega) hfresh_rest hrest_sat
                          refine ⟨a', ?_, ?_⟩
                          · intro v hv
                            rw [ha'_ext v (by omega)]
                            show (if v = f then false else a v) = a v; rw [if_neg (by omega)]
                          · have heq : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).1
                                = [l, l₂, ⟨f, true⟩] ::
                                  (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 := by
                              simp [splitClauseAux]
                            rw [heq]
                            show (evalClause a' [l, l₂, ⟨f, true⟩] &&
                              evalFormula a' (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1) = true
                            have hfirst : evalClause a' [l, l₂, ⟨f, true⟩] = true := by
                              apply evalClause_true_of_exists_true
                              refine ⟨l₂, by simp, ?_⟩
                              have hlit : evalLit a' l₂ = evalLit a l₂ := by
                                unfold evalLit
                                rw [ha'_ext l₂.1 (by have := hfresh l₂ (by simp); omega)]
                                show (if l₂.2 then (if l₂.1 = f then false else a l₂.1) else !(if l₂.1 = f then false else a l₂.1)) = (if l₂.2 then a l₂.1 else !a l₂.1)
                                rw [if_neg (show l₂.1 ≠ f from by intro h; have hlt : f < f := h ▸ hfresh l₂ (by simp); omega)]
                              rw [hlit]; exact hb
                            rw [hfirst, ha'_form]; simp
                        · -- z := true; el resto de la clausula ya satisface
                          have hrest : evalClause a (l₃ :: d :: rest') = true := by
                            obtain ⟨m, hm, hmval⟩ := evalClause_eq_true_iff.mp hs
                            rcases List.mem_cons.mp hm with rfl | hmem
                            · exact absurd hmval ha
                            · rcases List.mem_cons.mp hmem with rfl | hmem
                              · exact absurd hmval hb
                              · exact evalClause_true_of_exists_true ⟨m, hmem, hmval⟩
                          let a₁ : Nat → Bool := fun v => if v = f then true else a v
                          have hrest_sat : evalClause a₁ (⟨f, false⟩ :: l₃ :: d :: rest') = true := by
                            obtain ⟨m, hm, hmval⟩ := evalClause_eq_true_iff.mp hrest
                            apply evalClause_true_of_exists_true
                            refine ⟨m, by simp [hm], ?_⟩
                            have hlit : evalLit a₁ m = evalLit a m := by
                              unfold evalLit
                              have hmf : m.1 ≠ f := by
                                have := hfresh m (by simp [hm]); omega
                              show (if m.2 then (if m.1 = f then true else a m.1) else !(if m.1 = f then true else a m.1)) = (if m.2 then a m.1 else !a m.1)
                              rw [if_neg hmf]
                            rw [hlit]; exact hmval
                          have hfresh_rest : ∀ m ∈ (⟨f, false⟩ :: l₃ :: d :: rest'), m.1 < f + 1 := by
                            intro m hm
                            rcases List.mem_cons.mp hm with rfl | hmem
                            · omega
                            · have hlt : m.1 < f := by
                                apply hfresh
                                simp only [List.mem_cons] at hmem ⊢
                                rcases hmem with rfl | rfl | hmem
                                · simp
                                · simp
                                · simp [hmem]
                              omega
                          obtain ⟨a', ha'_ext, ha'_form⟩ := ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) a₁ (by
                            simp only [List.length_cons] at hlen ⊢; omega) hfresh_rest hrest_sat
                          refine ⟨a', ?_, ?_⟩
                          · intro v hv
                            rw [ha'_ext v (by omega)]
                            show (if v = f then true else a v) = a v; rw [if_neg (by omega)]
                          · have heq : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).1
                                = [l, l₂, ⟨f, true⟩] ::
                                  (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 := by
                              simp [splitClauseAux]
                            rw [heq]
                            show (evalClause a' [l, l₂, ⟨f, true⟩] &&
                              evalFormula a' (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1) = true
                            have hfirst : evalClause a' [l, l₂, ⟨f, true⟩] = true := by
                              apply evalClause_true_of_exists_true
                              refine ⟨⟨f, true⟩, by simp, ?_⟩
                              simp [evalLit, ha'_ext f (by omega), a₁]
                            rw [hfirst, ha'_form]; simp

theorem splitClauseAux_sat_reverse : ∀ (fuel : Nat) (c : List Lit) (f : Nat) (a : Nat → Bool),
    c.length ≤ fuel → evalFormula a (splitClauseAux fuel c f).1 = true → evalClause a c = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro c f a hlen h
      cases c with
      | nil => simp [splitClauseAux, evalClause, evalFormula] at h
      | cons l cs => simp at hlen
  | succ fuel ih =>
      intro c f a hlen h
      cases c with
      | nil => simp [splitClauseAux, evalClause, evalFormula] at h
      | cons l cs =>
          cases cs with
          | nil =>
              have hall := evalFormula_true_forall h
              by_cases hl : evalLit a l = true
              · exact evalClause_true_of_exists_true ⟨l, by simp, hl⟩
              · have hl' : evalLit a l = false := by
                  cases hv : evalLit a l with
                  | true => exact absurd hv hl
                  | false => rfl
                cases h1 : a f <;> cases h2 : a (f + 1)
                · have hcl : [l, ⟨f, true⟩, ⟨f + 1, true⟩] ∈
                      (splitClauseAux (fuel + 1) [l] f).1 := by simp [splitClauseAux]
                  have htrue := hall _ hcl
                  have hfalse : evalClause a [l, ⟨f, true⟩, ⟨f + 1, true⟩] = false :=
                    evalClause_false_of_forall_false (by
                      intro x hx
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact hl'
                      · simp [evalLit, h1, h2]
                      · simp [evalLit, h1, h2])
                  rw [hfalse] at htrue; simp at htrue
                · have hcl : [l, ⟨f, true⟩, ⟨f + 1, false⟩] ∈
                      (splitClauseAux (fuel + 1) [l] f).1 := by simp [splitClauseAux]
                  have htrue := hall _ hcl
                  have hfalse : evalClause a [l, ⟨f, true⟩, ⟨f + 1, false⟩] = false :=
                    evalClause_false_of_forall_false (by
                      intro x hx
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact hl'
                      · simp [evalLit, h1, h2]
                      · simp [evalLit, h1, h2])
                  rw [hfalse] at htrue; simp at htrue
                · have hcl : [l, ⟨f, false⟩, ⟨f + 1, true⟩] ∈
                      (splitClauseAux (fuel + 1) [l] f).1 := by simp [splitClauseAux]
                  have htrue := hall _ hcl
                  have hfalse : evalClause a [l, ⟨f, false⟩, ⟨f + 1, true⟩] = false :=
                    evalClause_false_of_forall_false (by
                      intro x hx
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact hl'
                      · simp [evalLit, h1, h2]
                      · simp [evalLit, h1, h2])
                  rw [hfalse] at htrue; simp at htrue
                · have hcl : [l, ⟨f, false⟩, ⟨f + 1, false⟩] ∈
                      (splitClauseAux (fuel + 1) [l] f).1 := by simp [splitClauseAux]
                  have htrue := hall _ hcl
                  have hfalse : evalClause a [l, ⟨f, false⟩, ⟨f + 1, false⟩] = false :=
                    evalClause_false_of_forall_false (by
                      intro x hx
                      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact hl'
                      · simp [evalLit, h1, h2]
                      · simp [evalLit, h1, h2])
                  rw [hfalse] at htrue; simp at htrue
          | cons l₂ cs₂ =>
              cases cs₂ with
              | nil =>
                  have hall := evalFormula_true_forall h
                  by_cases h1 : evalLit a l = true
                  · exact evalClause_true_of_exists_true ⟨l, by simp, h1⟩
                  · by_cases h2 : evalLit a l₂ = true
                    · exact evalClause_true_of_exists_true ⟨l₂, by simp, h2⟩
                    · have hl' : evalLit a l = false := by
                        cases hv : evalLit a l with
                        | true => exact absurd hv h1
                        | false => rfl
                      have hl₂' : evalLit a l₂ = false := by
                        cases hv : evalLit a l₂ with
                        | true => exact absurd hv h2
                        | false => rfl
                      cases h1' : a f
                      · have hcl : [l, l₂, ⟨f, true⟩] ∈ (splitClauseAux (fuel + 1) [l, l₂] f).1 := by
                          simp [splitClauseAux]
                        have := hall _ hcl
                        have hfalse : evalClause a [l, l₂, ⟨f, true⟩] = false :=
                          evalClause_false_of_forall_false (by
                            intro x hx
                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl
                            · exact hl'
                            · exact hl₂'
                            · simp [evalLit, h1'])
                        simp [hfalse] at this
                      · have hcl : [l, l₂, ⟨f, false⟩] ∈ (splitClauseAux (fuel + 1) [l, l₂] f).1 := by
                          simp [splitClauseAux]
                        have := hall _ hcl
                        have hfalse : evalClause a [l, l₂, ⟨f, false⟩] = false :=
                          evalClause_false_of_forall_false (by
                            intro x hx
                            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                            rcases hx with rfl | rfl | rfl
                            · exact hl'
                            · exact hl₂'
                            · simp [evalLit, h1'])
                        simp [hfalse] at this
              | cons l₃ rest =>
                  cases rest with
                  | nil =>
                      have hall := evalFormula_true_forall h
                      have hmem : [l, l₂, l₃] ∈ (splitClauseAux (fuel + 1) [l, l₂, l₃] f).1 := by
                        simp [splitClauseAux]
                      exact hall _ hmem
                  | cons d rest' =>
                      have heq : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).1
                          = [l, l₂, ⟨f, true⟩] ::
                            (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 := by
                        simp [splitClauseAux]
                      rw [heq] at h
                      have hrest : evalFormula a
                          (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 = true := by
                        have h2 : (evalClause a [l, l₂, ⟨f, true⟩] &&
                            evalFormula a (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1) = true := h
                        rw [Bool.and_eq_true] at h2
                        exact h2.2
                      cases h1 : a f
                      · have hfirst : evalClause a [l, l₂, ⟨f, true⟩] = true := by
                          have h2 : (evalClause a [l, l₂, ⟨f, true⟩] &&
                              evalFormula a (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1) = true := h
                          rw [Bool.and_eq_true] at h2
                          exact h2.1
                        obtain ⟨m, hm, hmval⟩ := evalClause_eq_true_iff.mp hfirst
                        rcases List.mem_cons.mp hm with rfl | hm
                        · exact evalClause_true_of_exists_true ⟨m, by simp, hmval⟩
                        · rcases List.mem_cons.mp hm with rfl | hm
                          · exact evalClause_true_of_exists_true ⟨m, by simp, hmval⟩
                          · rw [List.mem_singleton.mp hm] at hmval; simp [evalLit, h1] at hmval
                      · have hrest_sat := ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) a (by
                            simp only [List.length_cons] at hlen ⊢; omega) hrest
                        obtain ⟨m, hm, hmval⟩ := evalClause_eq_true_iff.mp hrest_sat
                        rcases List.mem_cons.mp hm with rfl | hm
                        · simp [evalLit, h1] at hmval
                        · exact evalClause_true_of_exists_true ⟨m, by simp [hm], hmval⟩

theorem splitClause_fresh_ge (c : List Lit) (f : Nat) :
    f ≤ (splitClause c f).2 :=
  splitClauseAux_fresh_ge c.length c f (by omega)

theorem splitClause_all_len_le_three (c : List Lit) (f : Nat) :
    ∀ cl ∈ (splitClause c f).1, cl.length ≤ 3 :=
  splitClauseAux_all_len_le_three c.length c f (by omega)

theorem splitClause_sat_forward {c : List Lit} {f : Nat} {a : Nat → Bool}
    (hfresh : ∀ l ∈ c, l.1 < f) (hs : evalClause a c = true) :
    ∃ a', (∀ v, v < f → a' v = a v) ∧ evalFormula a' (splitClause c f).1 = true :=
  splitClauseAux_sat_forward c.length c f a (by omega) hfresh hs

theorem splitClause_sat_reverse {c : List Lit} {f : Nat} {a : Nat → Bool}
    (h : evalFormula a (splitClause c f).1 = true) : evalClause a c = true :=
  splitClauseAux_sat_reverse c.length c f a (by omega) h

theorem splitClause_sat_iff {c : List Lit} {f : Nat} (hfresh : ∀ l ∈ c, l.1 < f) :
    (∃ a, evalClause a c = true) ↔ (∃ a', evalFormula a' (splitClause c f).1 = true) := by
  constructor
  · rintro ⟨a, hs⟩
    exact ⟨(splitClause_sat_forward hfresh hs).choose, (splitClause_sat_forward hfresh hs).choose_spec.2⟩
  · rintro ⟨a, h⟩
    exact ⟨a, splitClause_sat_reverse h⟩

theorem splitClauseAux_fresh_bound : ∀ (fuel : Nat) (c : List Lit) (f : Nat),
    c.length ≤ fuel → (∀ l ∈ c, l.1 < f) →
    ∀ l ∈ (splitClauseAux fuel c f).1.flatten, l.1 < (splitClauseAux fuel c f).2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro c f hlen hfresh l hl
      cases c with
      | nil => simp [splitClauseAux] at hl
      | cons l cs => simp at hlen
  | succ fuel ih =>
      intro c f hlen hfresh m hm
      cases c with
      | nil => simp [splitClauseAux] at hm
      | cons l cs =>
          cases cs with
          | nil =>
              have hmem : m ∈ ([l, ⟨f, true⟩, ⟨f + 1, true⟩] ++
                  ([l, ⟨f, true⟩, ⟨f + 1, false⟩] ++
                  ([l, ⟨f, false⟩, ⟨f + 1, true⟩] ++ ([l, ⟨f, false⟩, ⟨f + 1, false⟩] ++ [])))) := by
                simpa [splitClauseAux] using hm
              simp only [splitClauseAux]
              rcases List.mem_append.mp hmem with hmem | hmem
              · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                rcases hmem with h | h | h <;> rw [h]
                · have h1 := hfresh l (by simp); omega
                · omega
                · omega
              · rcases List.mem_append.mp hmem with hmem | hmem
                · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h <;> rw [h]
                  · have h1 := hfresh l (by simp); omega
                  · omega
                  · omega
                · rcases List.mem_append.mp hmem with hmem | hmem
                  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h | h | h <;> rw [h]
                    · have h1 := hfresh l (by simp); omega
                    · omega
                    · omega
                  · simp only [List.append_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h | h | h <;> rw [h]
                    · have h1 := hfresh l (by simp); omega
                    · omega
                    · omega
          | cons l₂ cs₂ =>
              cases cs₂ with
              | nil =>
                  have hmem : m ∈ ([l, l₂, ⟨f, true⟩] ++ ([l, l₂, ⟨f, false⟩] ++ [])) := by
                    simpa [splitClauseAux] using hm
                  simp only [splitClauseAux]
                  rcases List.mem_append.mp hmem with hmem | hmem
                  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h | h | h <;> rw [h]
                    · have h1 := hfresh l (by simp); omega
                    · have h1 := hfresh l₂ (by simp); omega
                    · omega
                  · simp only [List.append_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                    rcases hmem with h | h | h <;> rw [h]
                    · have h1 := hfresh l (by simp); omega
                    · have h1 := hfresh l₂ (by simp); omega
                    · omega
              | cons l₃ rest =>
                  cases rest with
                  | nil =>
                      simp [splitClauseAux] at hm ⊢
                      rcases hm with h | h | h <;> rw [h]
                      · exact hfresh l (by simp)
                      · exact hfresh l₂ (by simp)
                      · exact hfresh l₃ (by simp)
                  | cons d rest' =>
                      have heq1 : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).1
                          = [l, l₂, ⟨f, true⟩] ::
                            (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).1 := by
                        simp [splitClauseAux]
                      have heq2 : (splitClauseAux (fuel + 1) (l :: l₂ :: l₃ :: d :: rest') f).2
                          = (splitClauseAux fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1)).2 := by
                        simp [splitClauseAux]
                      rw [heq1] at hm; rw [heq2]
                      simp only [List.flatten_cons] at hm
                      rcases List.mem_append.mp hm with hmem | hmem
                      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
                        rcases hmem with h | h | h <;> rw [h]
                        · have h1 := hfresh l (by simp)
                          have h2 := splitClauseAux_fresh_ge fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) (by
                            simp only [List.length_cons] at hlen ⊢; omega)
                          omega
                        · have h1 := hfresh l₂ (by simp)
                          have h2 := splitClauseAux_fresh_ge fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) (by
                            simp only [List.length_cons] at hlen ⊢; omega)
                          omega
                        · have h2 := splitClauseAux_fresh_ge fuel (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) (by
                            simp only [List.length_cons] at hlen ⊢; omega); omega
                      · exact ih (⟨f, false⟩ :: l₃ :: d :: rest') (f + 1) (by
                          simp only [List.length_cons] at hlen ⊢; omega) (by
                          intro m hm
                          rcases List.mem_cons.mp hm with rfl | hmem
                          · omega
                          · have hlt := hfresh m (by
                              simp only [List.mem_cons] at hmem ⊢
                              rcases hmem with rfl | rfl | hmem
                              · simp
                              · simp
                              · simp [hmem])
                            omega) m hmem

theorem splitClause_fresh_bound {c : List Lit} {f : Nat} (hfresh : ∀ l ∈ c, l.1 < f) :
    ∀ l ∈ (splitClause c f).1.flatten, l.1 < (splitClause c f).2 :=
  splitClauseAux_fresh_bound c.length c f (by omega) hfresh

theorem evalLit_congr {a₁ a₂ : Nat → Bool} {l : Lit} (h : a₁ l.1 = a₂ l.1) :
    evalLit a₁ l = evalLit a₂ l := by
  unfold evalLit; rw [h]

theorem evalClause_congr {a₁ a₂ : Nat → Bool} {c : List Lit}
    (h : ∀ l ∈ c, a₁ l.1 = a₂ l.1) : evalClause a₁ c = evalClause a₂ c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
      show (evalLit a₁ l || evalClause a₁ cs) = (evalLit a₂ l || evalClause a₂ cs)
      rw [evalLit_congr (h l (by simp)), ih (fun m hm => h m (by simp [hm]))]

theorem evalFormula_congr {a₁ a₂ : Nat → Bool} {φ : List (List Lit)}
    (h : ∀ l ∈ φ.flatten, a₁ l.1 = a₂ l.1) : evalFormula a₁ φ = evalFormula a₂ φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      show (evalClause a₁ c && evalFormula a₁ cs) = (evalClause a₂ c && evalFormula a₂ cs)
      rw [evalClause_congr (fun l hl => h l (by simp [hl])), ih (fun l hl => h l (by simp [hl]))]

/-- Reduccion de la formula completa: aplica splitClause a cada
    clausula, encadenando la siguiente variable fresca. -/
theorem reduceFormula_fresh_ge (φ : List (List Lit)) (f : Nat) :
    f ≤ (reduceFormula φ f).2 := by
  induction φ generalizing f with
  | nil => simp [reduceFormula]
  | cons c cs ih =>
      have h1 : f ≤ (splitClause c f).2 := splitClause_fresh_ge c f
      have h2 := ih (f := (splitClause c f).2)
      have hdef : (reduceFormula (c :: cs) f).2 = (reduceFormula cs (splitClause c f).2).2 := by
        simp [reduceFormula]
      omega

theorem reduceFormula_all_len_le_three (φ : List (List Lit)) (f : Nat) :
    ∀ cl ∈ (reduceFormula φ f).1, cl.length ≤ 3 := by
  induction φ generalizing f with
  | nil => intro cl hcl; simp [reduceFormula] at hcl
  | cons c cs ih =>
      have hdef : (reduceFormula (c :: cs) f).1
          = (splitClause c f).1 ++ (reduceFormula cs (splitClause c f).2).1 := by
        simp [reduceFormula]
      rw [hdef]
      intro cl hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact splitClause_all_len_le_three c f _ hcl
      · exact ih _ _ hcl

theorem reduceFormula_sat_forward : ∀ (φ : List (List Lit)) (f : Nat) (a : Nat → Bool),
    (∀ l ∈ φ.flatten, l.1 < f) → evalFormula a φ = true →
    ∃ a', (∀ v, v < f → a' v = a v) ∧ evalFormula a' (reduceFormula φ f).1 = true := by
  intro φ
  induction φ with
  | nil =>
      intro f a _ ha
      exact ⟨a, fun _ _ => rfl, by simpa [reduceFormula] using ha⟩
  | cons c cs ih =>
      intro f a hfresh ha
      have hfresh_c : ∀ l ∈ c, l.1 < f := fun l hl => hfresh l (by simp [hl])
      have hfresh_cs : ∀ l ∈ cs.flatten, l.1 < (splitClause c f).2 := by
        intro l hl
        have hlt := hfresh l (by simp [hl])
        have hge := splitClause_fresh_ge c f
        omega
      have hc : evalClause a c = true := by
        have h2 : (evalClause a c && evalFormula a cs) = true := ha
        rw [Bool.and_eq_true] at h2; exact h2.1
      have hcs : evalFormula a cs = true := by
        have h2 : (evalClause a c && evalFormula a cs) = true := ha
        rw [Bool.and_eq_true] at h2; exact h2.2
      obtain ⟨a₁, ha₁_ext, ha₁_form⟩ := splitClause_sat_forward hfresh_c hc
      have hcs₁ : evalFormula a₁ cs = true := by
        rw [evalFormula_congr (a₁ := a₁) (a₂ := a) (by
          intro l hl
          exact ha₁_ext l.1 (hfresh l (by simp [hl])))]
        exact hcs
      obtain ⟨a', ha'_ext, ha'_form⟩ := ih (splitClause c f).2 a₁ hfresh_cs hcs₁
      refine ⟨a', ?_, ?_⟩
      · intro v hv
        rw [ha'_ext v (by
          have := splitClause_fresh_ge c f; omega)]
        exact ha₁_ext v hv
      · have hdef : (reduceFormula (c :: cs) f).1
            = (splitClause c f).1 ++ (reduceFormula cs (splitClause c f).2).1 := by
          simp [reduceFormula]
        rw [hdef, evalFormula_append]
        have hleft : evalFormula a' (splitClause c f).1 = true := by
          have hcong : evalFormula a' (splitClause c f).1 = evalFormula a₁ (splitClause c f).1 := by
            apply evalFormula_congr
            intro l hl
            exact ha'_ext l.1 (splitClause_fresh_bound hfresh_c l hl)
          rw [hcong]; exact ha₁_form
        rw [hleft, ha'_form]; simp

theorem reduceFormula_sat_reverse : ∀ (φ : List (List Lit)) (f : Nat) (a : Nat → Bool),
    evalFormula a (reduceFormula φ f).1 = true → evalFormula a φ = true := by
  intro φ
  induction φ with
  | nil => intro f a h; simpa [reduceFormula] using h
  | cons c cs ih =>
      intro f a h
      have hdef : (reduceFormula (c :: cs) f).1
          = (splitClause c f).1 ++ (reduceFormula cs (splitClause c f).2).1 := by
        simp [reduceFormula]
      rw [hdef, evalFormula_append] at h
      rw [Bool.and_eq_true] at h
      have hc : evalClause a c = true := splitClause_sat_reverse h.1
      have hcs : evalFormula a cs = true := ih (splitClause c f).2 a h.2
      show (evalClause a c && evalFormula a cs) = true
      rw [hc, hcs]; simp

theorem reduceFormula_sat_iff {φ : List (List Lit)} {f : Nat}
    (hfresh : ∀ l ∈ φ.flatten, l.1 < f) :
    Satisfiable φ ↔ Satisfiable (reduceFormula φ f).1 := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(reduceFormula_sat_forward φ f a hfresh ha).choose,
      (reduceFormula_sat_forward φ f a hfresh ha).choose_spec.2⟩
  · rintro ⟨a, h⟩
    exact ⟨a, reduceFormula_sat_reverse φ f a h⟩

theorem list_le_sum_of_mem : ∀ {ls : List Nat} {x : Nat}, x ∈ ls → x ≤ ls.sum := by
  intro ls
  induction ls with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [List.sum_cons]
      · have hle := ih hx; simp [List.sum_cons] at hle ⊢; omega

theorem sat_iff_3cnf (φ : List (List Lit)) :
    Satisfiable φ ↔ ∃ f, (∀ l ∈ φ.flatten, l.1 < f) ∧
      Is3CNF (reduceFormula φ f).1 ∧ Satisfiable (reduceFormula φ f).1 := by
  constructor
  · intro h
    refine ⟨(φ.flatten.map Prod.fst).sum + 1, ?_, ?_, ?_⟩
    · intro l hl
      have hle : l.1 ≤ (φ.flatten.map Prod.fst).sum := by
        apply list_le_sum_of_mem
        exact List.mem_map.mpr ⟨l, hl, rfl⟩
      omega
    · exact reduceFormula_all_len_le_three φ _
    · exact (reduceFormula_sat_iff (by
        intro l hl
        have hle : l.1 ≤ (φ.flatten.map Prod.fst).sum := by
          apply list_le_sum_of_mem
          exact List.mem_map.mpr ⟨l, hl, rfl⟩
        omega)).mp h
  · rintro ⟨f, hf, -, hsat⟩
    exact (reduceFormula_sat_iff hf).mpr hsat

#print axioms sat_iff_3cnf
#print axioms reduceFormula_sat_iff

end PvsNP
