-- Cook-Levin: SAT es NP-completo. Formalizacion del nucleo
-- (notes/03 §2). Sin Mathlib: modelo de maquina abstracto con
-- cinta finita (las celdas fuera de la lista son el blanco 0),
-- cabezal en Nat con clamp a la izquierda, y transiciones
-- no deterministas como listas. La traza es una funcion
-- t ↦ configuracion. Esta ronda: definiciones, codificacion y
-- completitud (traza aceptante -> formula satisfacible).
-- Sonoridad (asignacion satisfactoria -> traza aceptante) en
-- la siguiente ronda.

import Formalization.SolutionSat3Sat

import Formalization.CookLevinDefs

namespace PvsNP

theorem Machine.state_lt {M : Machine} (hM : M.Valid) {q : Nat} (hq : q ∈ M.states) :
    q < M.states.length := by
  rw [hM.2.2.2.1] at hq; exact List.mem_range.mp hq

theorem Machine.symbol_lt {M : Machine} (hM : M.Valid) {s : Nat} (hs : s ∈ M.symbols) :
    s < M.symbols.length := by
  rw [hM.2.2.2.2.1] at hs; exact List.mem_range.mp hs

/-- Configuracion: (estado, posicion del cabezal, cinta finita). -/
theorem tapeAt_updateTape_self (tape : List Symbol) (p : Nat) (s : Symbol) :
    tapeAt (updateTape tape p s) p = s := by
  induction p generalizing tape with
  | zero => cases tape with | nil => rfl | cons x xs => rfl
  | succ p ih => cases tape with
    | nil => exact ih []
    | cons x xs => exact ih xs

theorem tapeAt_updateTape_of_ne {tape : List Symbol} {p p' : Nat} {s' : Symbol} (h : p' ≠ p) :
    tapeAt (updateTape tape p s') p' = tapeAt tape p' := by
  induction p generalizing tape p' with
  | zero => cases tape with
    | nil => cases p' with
      | zero => exact absurd rfl h
      | succ p' => rfl
    | cons x xs => cases p' with
      | zero => exact absurd rfl h
      | succ p' => rfl
  | succ p ih => cases p' with
    | zero => cases tape with | nil => rfl | cons x xs => rfl
    | succ p' => cases tape with
      | nil => exact ih (by omega)
      | cons x xs => exact ih (by omega)

/-- Movimiento del cabezal (Left en 0 permanece en 0). -/
theorem stateVar_range {M : Machine} {t q : Nat} (hq : q < M.states.length) :
    stateVar M t q < (t + 1) * M.states.length := by
  unfold stateVar
  rw [Nat.succ_mul]
  omega

theorem headVar_range {M : Machine} {input : List Symbol} {T t p : Nat}
    (ht : t ≤ T) (hp : p < Pmax input T) :
    (T + 1) * M.states.length ≤ headVar M input T t p ∧
      headVar M input T t p < (T + 1) * M.states.length + (T + 1) * Pmax input T := by
  unfold headVar
  have h1 : t * Pmax input T ≤ T * Pmax input T := Nat.mul_le_mul_right _ ht
  have h3 : (T + 1) * Pmax input T = T * Pmax input T + Pmax input T := Nat.succ_mul _ _
  constructor <;> omega

theorem symVar_range {M : Machine} {input : List Symbol} {T t p s : Nat}
    (hs : s < M.symbols.length) :
    (T + 1) * M.states.length + (T + 1) * Pmax input T ≤ symVar M input T t p s := by
  unfold symVar
  rw [Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Cota superior de `symVar`: el índice de una variable de símbolo
    es polinómico en `T`, `Pmax` y los tamaños de la máquina (a
    diferencia de `symVar_range`, que solo da la cota inferior). -/
theorem symVar_lt {M : Machine} {input : List Symbol} {T t p s : Nat}
    (ht : t ≤ T) (hp : p < Pmax input T) (hs : s < M.symbols.length) :
    symVar M input T t p s <
      (T + 1) * M.states.length + (T + 1) * Pmax input T +
        ((T + 1) * Pmax input T + 1) * M.symbols.length := by
  unfold symVar
  have h1 : t * Pmax input T + p ≤ (T + 1) * Pmax input T := by
    have hmul : t * Pmax input T ≤ T * Pmax input T := Nat.mul_le_mul_right _ ht
    have hsucc : (T + 1) * Pmax input T = T * Pmax input T + Pmax input T := Nat.succ_mul _ _
    omega
  have h2 : (t * Pmax input T + p) * M.symbols.length ≤
      ((T + 1) * Pmax input T) * M.symbols.length := Nat.mul_le_mul_right _ h1
  have h3 : ((T + 1) * Pmax input T + 1) * M.symbols.length =
      ((T + 1) * Pmax input T) * M.symbols.length + M.symbols.length := by
    rw [Nat.add_mul, Nat.one_mul]
  have hpos : 0 < M.symbols.length := by omega
  omega

/-- Exactamente uno: al menos una verdadera y a lo sumo una. -/
theorem mul_add_inj {L a₁ a₂ b₁ b₂ : Nat} (h1 : b₁ < L) (h2 : b₂ < L)
    (h : a₁ * L + b₁ = a₂ * L + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hlt : a₁ < a₂
  · have hge : a₁ * L + L ≤ a₂ * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    omega
  by_cases heq : a₁ = a₂
  · subst heq; exact ⟨rfl, by omega⟩
  · have hgt : a₂ < a₁ := by omega
    have hge : a₂ * L + L ≤ a₁ * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
    omega

theorem stateVar_inj {M : Machine} {t₁ t₂ q₁ q₂ : Nat}
    (h1 : q₁ < M.states.length) (h2 : q₂ < M.states.length)
    (h : stateVar M t₁ q₁ = stateVar M t₂ q₂) : t₁ = t₂ ∧ q₁ = q₂ :=
  mul_add_inj h1 h2 h

theorem headVar_inj {M : Machine} {input : List Symbol} {T t₁ t₂ p₁ p₂ : Nat}
    (hp1 : p₁ < Pmax input T) (hp2 : p₂ < Pmax input T)
    (h : headVar M input T t₁ p₁ = headVar M input T t₂ p₂) : t₁ = t₂ ∧ p₁ = p₂ := by
  unfold headVar at h
  have h' : t₁ * Pmax input T + p₁ = t₂ * Pmax input T + p₂ := by omega
  exact mul_add_inj hp1 hp2 h'

theorem symVar_inj {M : Machine} {input : List Symbol} {T t₁ t₂ p₁ p₂ s₁ s₂ : Nat}
    (hp1 : p₁ < Pmax input T) (hp2 : p₂ < Pmax input T)
    (hs1 : s₁ < M.symbols.length) (hs2 : s₂ < M.symbols.length)
    (h : symVar M input T t₁ p₁ s₁ = symVar M input T t₂ p₂ s₂) :
    t₁ = t₂ ∧ p₁ = p₂ ∧ s₁ = s₂ := by
  unfold symVar at h
  have h' : (t₁ * Pmax input T + p₁) * M.symbols.length + s₁ =
      (t₂ * Pmax input T + p₂) * M.symbols.length + s₂ := by omega
  obtain ⟨hu, hs⟩ := mul_add_inj hs1 hs2 h'
  obtain ⟨ht, hp⟩ := mul_add_inj hp1 hp2 hu
  exact ⟨ht, hp, hs⟩

theorem traceAssignment_stateVar_true {M : Machine} {input : List Symbol} {T t q : Nat}
    {trace : Nat → Config} (ht : t ≤ T) (hq : q ∈ M.states) (hstate : q = (trace t).1) :
    traceAssignment M input T trace (stateVar M t q) = true := by
  unfold traceAssignment
  rw [dif_pos]
  exact Or.inl ⟨t, q, ht, hq, rfl, hstate⟩

theorem traceAssignment_stateVar_false {M : Machine} {input : List Symbol} {T t q : Nat}
    {trace : Nat → Config} (hM : M.Valid) (ht : t ≤ T) (hq : q ∈ M.states)
    (hne : q ≠ (trace t).1) :
    traceAssignment M input T trace (stateVar M t q) = false := by
  unfold traceAssignment
  rw [dif_neg]
  rintro (⟨t', q', ht', hq', hv, hstate⟩ | ⟨t', p', ht', hp', hv, hhead⟩ |
    ⟨t', p', s', ht', hp', hs', hv, hsym⟩)
  · have h := stateVar_inj (M := M) (Machine.state_lt hM hq) (Machine.state_lt hM hq') hv
    exact hne (h.2.trans (h.1.symm ▸ hstate))
  · have hlt := stateVar_range (M := M) (t := t) (Machine.state_lt hM hq)
    have hge := (headVar_range (M := M) ht' hp').1
    have hle : (t + 1) * M.states.length ≤ (T + 1) * M.states.length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
    omega
  · have hlt := stateVar_range (M := M) (t := t) (Machine.state_lt hM hq)
    have hge := symVar_range (M := M) (input := input) (T := T) (t := t') (p := p') (Machine.symbol_lt hM hs')
    have hle : (t + 1) * M.states.length ≤ (T + 1) * M.states.length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)
    omega

theorem traceAssignment_headVar_true {M : Machine} {input : List Symbol} {T t p : Nat}
    {trace : Nat → Config} (ht : t ≤ T) (hp : p < Pmax input T) (hhead : p = (trace t).2.1) :
    traceAssignment M input T trace (headVar M input T t p) = true := by
  unfold traceAssignment
  rw [dif_pos]
  exact Or.inr (Or.inl ⟨t, p, ht, hp, rfl, hhead⟩)

theorem traceAssignment_headVar_false {M : Machine} {input : List Symbol} {T t p : Nat}
    {trace : Nat → Config} (hM : M.Valid) (ht : t ≤ T) (hp : p < Pmax input T)
    (hne : p ≠ (trace t).2.1) :
    traceAssignment M input T trace (headVar M input T t p) = false := by
  unfold traceAssignment
  rw [dif_neg]
  rintro (⟨t', q', ht', hq', hv, hstate⟩ | ⟨t', p', ht', hp', hv, hhead⟩ |
    ⟨t', p', s', ht', hp', hs', hv, hsym⟩)
  · have hge := (headVar_range (M := M) ht hp).1
    have hlt := stateVar_range (M := M) (t := t') (Machine.state_lt hM hq')
    have hle : (t' + 1) * M.states.length ≤ (T + 1) * M.states.length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ ht')
    omega
  · have h := headVar_inj (M := M) hp hp' hv
    exact hne (h.2.trans (h.1.symm ▸ hhead))
  · have hge := (headVar_range (M := M) ht hp).2
    have hge' := symVar_range (M := M) (input := input) (T := T) (t := t') (p := p') (Machine.symbol_lt hM hs')
    omega

theorem traceAssignment_symVar_true {M : Machine} {input : List Symbol} {T t p s : Nat}
    {trace : Nat → Config} (ht : t ≤ T) (hp : p < Pmax input T) (hs : s ∈ M.symbols)
    (hsym : s = tapeAt (trace t).2.2 p) :
    traceAssignment M input T trace (symVar M input T t p s) = true := by
  unfold traceAssignment
  rw [dif_pos]
  exact Or.inr (Or.inr ⟨t, p, s, ht, hp, hs, rfl, hsym⟩)

theorem traceAssignment_symVar_false {M : Machine} {input : List Symbol} {T t p s : Nat}
    {trace : Nat → Config} (hM : M.Valid) (ht : t ≤ T) (hp : p < Pmax input T)
    (hs : s ∈ M.symbols) (hne : s ≠ tapeAt (trace t).2.2 p) :
    traceAssignment M input T trace (symVar M input T t p s) = false := by
  unfold traceAssignment
  rw [dif_neg]
  rintro (⟨t', q', ht', hq', hv, hstate⟩ | ⟨t', p', ht', hp', hv, hhead⟩ |
    ⟨t', p', s', ht', hp', hs', hv, hsym⟩)
  · have hge := symVar_range (M := M) (input := input) (T := T) (t := t) (p := p) (Machine.symbol_lt hM hs)
    have hlt := stateVar_range (M := M) (t := t') (Machine.state_lt hM hq')
    have hle : (t' + 1) * M.states.length ≤ (T + 1) * M.states.length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ ht')
    omega
  · have hge := symVar_range (M := M) (input := input) (T := T) (t := t) (p := p) (Machine.symbol_lt hM hs)
    have hlt := (headVar_range (M := M) ht' hp').2
    omega
  · have h := symVar_inj (M := M) hp hp' (Machine.symbol_lt hM hs) (Machine.symbol_lt hM hs') hv
    exact hne (h.2.2.trans (h.1.symm ▸ (h.2.1.symm ▸ hsym)))

theorem tapeAt_of_lt {tape : List Symbol} {p : Nat} (hp : p < tape.length) :
    tapeAt tape p = tape[p] := by
  simp [tapeAt, List.getElem?_eq_getElem hp]

theorem tapeAt_of_ge {tape : List Symbol} {p : Nat} (hp : tape.length ≤ p) :
    tapeAt tape p = 0 := by
  simp [tapeAt, List.getElem?_eq_none_iff.mpr hp]

/-- Invariantes de una traza: estados y simbolos dentro de las
    listas declaradas y cabezal dentro de Pmax. -/
theorem trace_invariants {M : Machine} (hM : M.Valid) {input : List Symbol}
    (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat} {trace : Nat → Config}
    (h0s : (trace 0).1 = M.start) (h0h : (trace 0).2.1 = 0)
    (h0t : ∀ p, tapeAt (trace 0).2.2 p = tapeAt input p)
    (hstep : ∀ t, t < T → Step M (trace t) (trace (t + 1))) :
    ∀ t, t ≤ T → (trace t).1 ∈ M.states ∧ (trace t).2.1 ≤ t ∧
      ∀ p, tapeAt (trace t).2.2 p ∈ M.symbols := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨h0s.symm ▸ hM.1, by omega, ?_⟩
      intro p
      by_cases hp : p < input.length
      · rw [h0t, tapeAt_of_lt hp]; exact hinput _ (List.getElem_mem hp)
      · rw [h0t, tapeAt_of_ge (show input.length ≤ p by omega)]; exact hM.2.2.1
  | succ t ih =>
      intro ht
      have hstep_t := hstep t (by omega)
      obtain ⟨q', s', mv, htr, hstate, hhead, htape⟩ := hstep_t
      obtain ⟨ih_state, ih_head, ih_tape⟩ := ih (by omega)
      have hq : (trace t).1 ∈ M.states := ih_state
      have hs : tapeAt (trace t).2.2 (trace t).2.1 ∈ M.symbols := ih_tape _
      obtain ⟨hq', hs'⟩ := hM.2.2.2.2.2 (trace t).1 (tapeAt (trace t).2.2 (trace t).2.1) hq hs (q', s', mv) htr
      refine ⟨by rw [hstate]; exact hq', ?_, ?_⟩
      · rw [hhead]
        have hmove : moveHead (trace t).2.1 mv ≤ (trace t).2.1 + 1 := by
          cases mv <;> simp [moveHead] <;> omega
        omega
      · intro p
        rw [htape]
        by_cases hp : p = (trace t).2.1
        · rw [hp, tapeAt_updateTape_self]; exact hs'
        · rw [tapeAt_updateTape_of_ne (by omega : p ≠ (trace t).2.1)]
          exact ih_tape p

theorem evalClause_exactlyOne_of_unique {a : Nat → Bool} {vars : List Nat}
    (h : (∃ v ∈ vars, a v = true) ∧ ∀ v ∈ vars, ∀ w ∈ vars, a v = true → a w = true → v = w) :
    ∀ cl ∈ exactlyOne vars, evalClause a cl = true := by
  obtain ⟨⟨v, hv_mem, hv_true⟩, huniq⟩ := h
  intro cl hcl
  unfold exactlyOne at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · rw [List.mem_singleton] at hcl
    rw [hcl]
    exact evalClause_true_of_exists_true ⟨(v, true), by simp [hv_mem], by simp [evalLit, hv_true]⟩
  · rw [List.mem_flatMap] at hcl
    obtain ⟨v₁, hv₁, hmem⟩ := hcl
    rw [List.mem_map] at hmem
    obtain ⟨v₂, hv₂, rfl⟩ := hmem
    rw [List.mem_filter] at hv₂
    obtain ⟨hv₂mem, hv₂gt⟩ := hv₂
    by_cases h1 : a v₁ = true
    · have hv₂false : a v₂ = false := by
        cases h : a v₂ with
        | true => exact absurd (huniq v₁ hv₁ v₂ hv₂mem h1 h) (Nat.ne_of_lt (by simpa using hv₂gt))
        | false => rfl
      exact evalClause_true_of_exists_true
        ⟨(v₂, false), by simp, by simp [evalLit, hv₂false]⟩
    · have hv₁false : a v₁ = false := by
        cases h : a v₁ with
        | true => exact absurd h h1
        | false => rfl
      exact evalClause_true_of_exists_true
        ⟨(v₁, false), by simp, by simp [evalLit, hv₁false]⟩

theorem stateUnique_of_trace {M : Machine} (hM : M.Valid) {input : List Symbol} {T t : Nat}
    {trace : Nat → Config} (ht : t ≤ T) (hstate : (trace t).1 ∈ M.states) :
    (∃ v ∈ M.states.map (stateVar M t), traceAssignment M input T trace v = true) ∧
    ∀ v ∈ M.states.map (stateVar M t), ∀ w ∈ M.states.map (stateVar M t),
      traceAssignment M input T trace v = true →
      traceAssignment M input T trace w = true → v = w := by
  constructor
  · exact ⟨stateVar M t (trace t).1, List.mem_map.mpr ⟨(trace t).1, hstate, rfl⟩,
      traceAssignment_stateVar_true (M := M) (input := input) (T := T) (trace := trace) (t := t) ht hstate rfl⟩
  · intro v hv w hw htrue htrue'
    rw [List.mem_map] at hv hw
    obtain ⟨q, hq, rfl⟩ := hv
    obtain ⟨q', hq', rfl⟩ := hw
    have hqeq : q = (trace t).1 := by
      by_cases hne : q = (trace t).1
      · exact hne
      · exfalso
        have hfalse : traceAssignment M input T trace (stateVar M t q) = false :=
          traceAssignment_stateVar_false (M := M) (input := input) (T := T) (trace := trace) (t := t) hM ht hq hne
        rw [htrue] at hfalse; simp at hfalse
    have hqeq' : q' = (trace t).1 := by
      by_cases hne : q' = (trace t).1
      · exact hne
      · exfalso
        have hfalse : traceAssignment M input T trace (stateVar M t q') = false :=
          traceAssignment_stateVar_false (M := M) (input := input) (T := T) (trace := trace) (t := t) hM ht hq' hne
        rw [htrue'] at hfalse; simp at hfalse
    rw [hqeq, hqeq']

theorem headUnique_of_trace {M : Machine} (hM : M.Valid) {input : List Symbol} {T t : Nat}
    {trace : Nat → Config} (ht : t ≤ T) (hhead : (trace t).2.1 < Pmax input T) :
    (∃ v ∈ (List.range (Pmax input T)).map (headVar M input T t),
      traceAssignment M input T trace v = true) ∧
    ∀ v ∈ (List.range (Pmax input T)).map (headVar M input T t),
      ∀ w ∈ (List.range (Pmax input T)).map (headVar M input T t),
      traceAssignment M input T trace v = true →
      traceAssignment M input T trace w = true → v = w := by
  constructor
  · exact ⟨headVar M input T t (trace t).2.1, List.mem_map.mpr ⟨(trace t).2.1, List.mem_range.mpr hhead, rfl⟩,
      traceAssignment_headVar_true (M := M) (input := input) (T := T) (trace := trace) (t := t) ht hhead rfl⟩
  · intro v hv w hw htrue htrue'
    rw [List.mem_map] at hv hw
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨p', hp', rfl⟩ := hw
    rw [List.mem_range] at hp hp'
    have hpeq : p = (trace t).2.1 := by
      by_cases hne : p = (trace t).2.1
      · exact hne
      · exfalso
        have hfalse : traceAssignment M input T trace (headVar M input T t p) = false :=
          traceAssignment_headVar_false (M := M) (input := input) (T := T) (trace := trace) (t := t) hM ht hp hne
        rw [htrue] at hfalse; simp at hfalse
    have hpeq' : p' = (trace t).2.1 := by
      by_cases hne : p' = (trace t).2.1
      · exact hne
      · exfalso
        have hfalse : traceAssignment M input T trace (headVar M input T t p') = false :=
          traceAssignment_headVar_false (M := M) (input := input) (T := T) (trace := trace) (t := t) hM ht hp' hne
        rw [htrue'] at hfalse; simp at hfalse
    rw [hpeq, hpeq']

theorem symUnique_of_trace {M : Machine} (hM : M.Valid) {input : List Symbol} {T t p : Nat}
    {trace : Nat → Config} (ht : t ≤ T) (hp : p < Pmax input T)
    (hsym : tapeAt (trace t).2.2 p ∈ M.symbols) :
    (∃ v ∈ M.symbols.map (symVar M input T t p),
      traceAssignment M input T trace v = true) ∧
    ∀ v ∈ M.symbols.map (symVar M input T t p),
      ∀ w ∈ M.symbols.map (symVar M input T t p),
      traceAssignment M input T trace v = true →
      traceAssignment M input T trace w = true → v = w := by
  constructor
  · exact ⟨symVar M input T t p (tapeAt (trace t).2.2 p),
      List.mem_map.mpr ⟨tapeAt (trace t).2.2 p, hsym, rfl⟩,
      traceAssignment_symVar_true (M := M) (input := input) (T := T) (trace := trace) (t := t) ht hp
        hsym rfl⟩
  · intro v hv w hw htrue htrue'
    rw [List.mem_map] at hv hw
    obtain ⟨s, hs, rfl⟩ := hv
    obtain ⟨s', hs', rfl⟩ := hw
    have hseq : s = tapeAt (trace t).2.2 p := by
      by_cases hne : s = tapeAt (trace t).2.2 p
      · exact hne
      · exfalso
        have hfalse : traceAssignment M input T trace (symVar M input T t p s) = false :=
          traceAssignment_symVar_false (M := M) (input := input) (T := T) (trace := trace) (t := t) hM ht hp hs hne
        rw [htrue] at hfalse; simp at hfalse
    have hseq' : s' = tapeAt (trace t).2.2 p := by
      by_cases hne : s' = tapeAt (trace t).2.2 p
      · exact hne
      · exfalso
        have hfalse : traceAssignment M input T trace (symVar M input T t p s') = false :=
          traceAssignment_symVar_false (M := M) (input := input) (T := T) (trace := trace) (t := t) hM ht hp hs' hne
        rw [htrue'] at hfalse; simp at hfalse
    rw [hseq, hseq']

theorem prefixClauses_sat_of_trace {M : Machine} (hM : M.Valid) {input : List Symbol}
    (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat} {trace : Nat → Config}
    (h0s : (trace 0).1 = M.start) (h0h : (trace 0).2.1 = 0)
    (h0t : ∀ p, tapeAt (trace 0).2.2 p = tapeAt input p)
    (hstep : ∀ t, t < T → Step M (trace t) (trace (t + 1)))
    (hacc : (trace T).1 = M.accept) :
    evalFormula (traceAssignment M input T trace)
      (stateClauses M T ++ headClauses M input T ++
      symClauses M input T ++ initialClauses M input T ++ acceptClauses M T) = true := by
  have hinv := trace_invariants hM hinput h0s h0h h0t hstep
  apply evalFormula_true_of_forall
  intro cl hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · rcases List.mem_append.mp hcl with hcl | hcl
    · rcases List.mem_append.mp hcl with hcl | hcl
      · rcases List.mem_append.mp hcl with hcl | hcl
        · -- stateClauses
          unfold stateClauses at hcl
          obtain ⟨t, ht, hcl'⟩ := List.mem_flatMap.mp hcl
          rw [List.mem_range] at ht
          exact evalClause_exactlyOne_of_unique (stateUnique_of_trace (M := M) (input := input) (T := T) (t := t) hM (by omega) (hinv t (by omega)).1) _ hcl'
        · -- headClauses
          unfold headClauses at hcl
          obtain ⟨t, ht, hcl'⟩ := List.mem_flatMap.mp hcl
          rw [List.mem_range] at ht
          have hheadbound : (trace t).2.1 < Pmax input T := by
            have hle := (hinv t (by omega)).2.1; unfold Pmax; omega
          exact evalClause_exactlyOne_of_unique (headUnique_of_trace (M := M) (input := input) (T := T) (t := t) hM (by omega) (by have := (hinv t (by omega)).2.1; unfold Pmax; omega)) _ hcl'
      · -- symClauses
        unfold symClauses at hcl
        obtain ⟨t, ht, hcl'⟩ := List.mem_flatMap.mp hcl
        rw [List.mem_range] at ht
        obtain ⟨p, hp, hcl'⟩ := List.mem_flatMap.mp hcl'
        rw [List.mem_range] at hp
        exact evalClause_exactlyOne_of_unique (symUnique_of_trace (M := M) (input := input) (T := T) (t := t) (p := p) hM (by omega) hp ((hinv t (by omega)).2.2 p)) _ hcl'
    · -- initialClauses
      unfold initialClauses at hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · rcases List.mem_append.mp hcl with hcl | hcl
        · rcases List.mem_cons.mp hcl with rfl | hcl
          · apply evalClause_true_of_exists_true
            refine ⟨(stateVar M 0 M.start, true), by simp, ?_⟩
            simp [evalLit]
            have hst : (trace 0).1 = M.start := h0s
            exact traceAssignment_stateVar_true (trace := trace) (by omega : (0:Nat) ≤ T) hM.1 hst.symm
          · rw [List.mem_singleton] at hcl; rw [hcl]
            apply evalClause_true_of_exists_true
            refine ⟨(headVar M input T 0 0, true), by simp, ?_⟩
            simp [evalLit]
            have hh : (trace 0).2.1 = 0 := h0h
            exact traceAssignment_headVar_true (trace := trace) (by omega : (0:Nat) ≤ T) (by simp [Pmax]) hh.symm
        · obtain ⟨p, hp, hcl'⟩ := List.mem_flatMap.mp hcl
          rw [List.mem_range] at hp
          rw [List.mem_singleton] at hcl'
          rw [hcl']
          apply evalClause_true_of_exists_true
          refine ⟨(symVar M input T 0 p (tapeAt input p), true), by simp, ?_⟩
          simp [evalLit]
          have htape : tapeAt (trace 0).2.2 p = tapeAt input p := h0t p
          exact traceAssignment_symVar_true (trace := trace) (by omega : (0:Nat) ≤ T) (by unfold Pmax; omega)
            (by rw [tapeAt_of_lt hp]; exact hinput _ (List.getElem_mem hp)) htape.symm
      · rw [List.mem_map] at hcl
        obtain ⟨p, hp, rfl⟩ := hcl
        rw [List.mem_range'] at hp
        obtain ⟨n, hn, hnlt⟩ := hp
        apply evalClause_true_of_exists_true
        refine ⟨(symVar M input T 0 p 0, true), by simp, ?_⟩
        simp [evalLit]
        have htape : tapeAt (trace 0).2.2 p = 0 := by
          have hle : input.length ≤ p := by omega
          rw [h0t, tapeAt_of_ge hle]
        exact traceAssignment_symVar_true (trace := trace) (by omega : (0:Nat) ≤ T) (by unfold Pmax; omega) hM.2.2.1 htape.symm
  · -- acceptClauses
    unfold acceptClauses at hcl
    rw [List.mem_singleton] at hcl; rw [hcl]
    apply evalClause_true_of_exists_true
    refine ⟨(stateVar M T M.accept, true), by simp, ?_⟩
    simp [evalLit]
    exact traceAssignment_stateVar_true (trace := trace) (by omega : T ≤ T) hM.2.1 hacc.symm
theorem transitionClauses_sat_of_trace {M : Machine} (hM : M.Valid)
    {input : List Symbol} (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat}
    {trace : Nat → Config} (h0s : (trace 0).1 = M.start) (h0h : (trace 0).2.1 = 0)
    (h0t : ∀ p, tapeAt (trace 0).2.2 p = tapeAt input p)
    (hstep : ∀ t, t < T → Step M (trace t) (trace (t + 1))) :
    evalFormula (traceAssignment M input T trace) (transitionClauses M input T) = true := by
  apply evalFormula_true_of_forall
  intro cl hcl
  unfold transitionClauses at hcl
  obtain ⟨t, ht, hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_range] at ht
  obtain ⟨q, hq, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨s, hs, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨p, hp, hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_range] at hp
  obtain ⟨q', hq', hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨s', hs', hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_map] at hcl
  obtain ⟨p'', hp'', rfl⟩ := hcl
  rw [List.mem_filter] at hp''
  obtain ⟨hp', hforbid⟩ := hp''
  rw [List.mem_range] at hp'
  -- la clausula prohibida: si alguna premisa es falsa en la traza,
  -- el literal negado correspondiente la satisface; si todas valen,
  -- la transicion existe, contra hforbid.
  have hstep_t := hstep t (by omega)
  obtain ⟨q'', s'', mv, htr, hstate, hhead, htape⟩ := hstep_t
  by_cases heq1 : (trace t).1 = q
  · by_cases heq2 : (trace t).2.1 = p
    · by_cases heq3 : tapeAt (trace t).2.2 p = s
      · by_cases heq4 : (trace (t + 1)).1 = q'
        · by_cases heq5 : tapeAt (trace (t + 1)).2.2 p = s'
          · by_cases heq6 : (trace (t + 1)).2.1 = p''
            · exfalso
              have htrans : hasTransitionB M q s q' s' p p'' = true := by
                unfold hasTransitionB
                rw [List.any_eq_true]
                refine ⟨(q'', s'', mv), ?_, ?_⟩
                · rw [heq1, heq2, heq3] at htr; exact htr
                · rw [decide_eq_true_eq]
                  refine ⟨?_, ?_, ?_⟩
                  · rw [← hstate, heq4]
                  · have hsym_eq : tapeAt (trace (t + 1)).2.2 (trace t).2.1 = s'' := by
                      rw [htape]; exact tapeAt_updateTape_self _ _ _
                    rw [heq2] at hsym_eq
                    exact hsym_eq.symm.trans heq5
                  · rw [← heq2, ← hhead]; exact heq6
              cases h : hasTransitionB M q s q' s' p p'' <;> simp [h] at htrans hforbid
            · apply evalClause_true_of_exists_true
              refine ⟨(headVar M input T (t + 1) p'', false), by simp, ?_⟩
              simp [evalLit]
              exact traceAssignment_headVar_false (trace := trace) hM (by omega) hp' (fun hEq => heq6 hEq.symm)
          · apply evalClause_true_of_exists_true
            refine ⟨(symVar M input T (t + 1) p s', false), by simp, ?_⟩
            simp [evalLit]
            exact traceAssignment_symVar_false (trace := trace) hM (by omega) hp hs' (fun hEq => heq5 hEq.symm)
        · apply evalClause_true_of_exists_true
          refine ⟨(stateVar M (t + 1) q', false), by simp, ?_⟩
          simp [evalLit]
          exact traceAssignment_stateVar_false (trace := trace) hM (by omega) hq' (fun hEq => heq4 hEq.symm)
      · apply evalClause_true_of_exists_true
        refine ⟨(symVar M input T t p s, false), by simp, ?_⟩
        simp [evalLit]
        exact traceAssignment_symVar_false (trace := trace) hM (by omega) hp hs (fun hEq => heq3 hEq.symm)
    · apply evalClause_true_of_exists_true
      refine ⟨(headVar M input T t p, false), by simp, ?_⟩
      simp [evalLit]
      exact traceAssignment_headVar_false (trace := trace) hM (by omega) hp (fun hEq => heq2 hEq.symm)
  · apply evalClause_true_of_exists_true
    refine ⟨(stateVar M t q, false), by simp, ?_⟩
    simp [evalLit]
    exact traceAssignment_stateVar_false (trace := trace) hM (by omega) hq (fun hEq => heq1 hEq.symm)

theorem frameClauses_sat_of_trace {M : Machine} (hM : M.Valid)
    {input : List Symbol} (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat}
    {trace : Nat → Config} (h0s : (trace 0).1 = M.start) (h0h : (trace 0).2.1 = 0)
    (h0t : ∀ p, tapeAt (trace 0).2.2 p = tapeAt input p)
    (hstep : ∀ t, t < T → Step M (trace t) (trace (t + 1))) :
    evalFormula (traceAssignment M input T trace) (frameClauses M input T) = true := by
  apply evalFormula_true_of_forall
  intro cl hcl
  unfold frameClauses at hcl
  obtain ⟨t, ht, hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_range] at ht
  obtain ⟨q, hq, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨s, hs, hcl⟩ := List.mem_flatMap.mp hcl
  obtain ⟨p, hp, hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_range] at hp
  obtain ⟨p', hp'', hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_filter] at hp''
  obtain ⟨hp', hne⟩ := hp''
  rw [List.mem_range] at hp'
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hcl
  have hstep_t := hstep t (by omega)
  obtain ⟨q'', s'', mv, htr, hstate, hhead, htape⟩ := hstep_t
  by_cases heq1 : (trace t).1 = q
  · by_cases heq2 : (trace t).2.1 = p
    · by_cases heq3 : tapeAt (trace t).2.2 p = s
      · by_cases heq4 : tapeAt (trace t).2.2 p' = s'
        · apply evalClause_true_of_exists_true
          refine ⟨(symVar M input T (t + 1) p' s', true), by simp, ?_⟩
          simp [evalLit]
          have htape' : tapeAt (trace (t + 1)).2.2 p' = s' := by
            have hne' : p' ≠ (trace t).2.1 := by rw [heq2]; exact decide_eq_true_iff.mp hne
            rw [htape, tapeAt_updateTape_of_ne hne']
            exact heq4
          exact traceAssignment_symVar_true (trace := trace) (by omega) hp' hs' htape'.symm
        · apply evalClause_true_of_exists_true
          refine ⟨(symVar M input T t p' s', false), by simp, ?_⟩
          simp [evalLit]
          exact traceAssignment_symVar_false (trace := trace) hM (by omega) hp' hs'
            (fun hEq => heq4 hEq.symm)
      · apply evalClause_true_of_exists_true
        refine ⟨(symVar M input T t p s, false), by simp, ?_⟩
        simp [evalLit]
        exact traceAssignment_symVar_false (trace := trace) hM (by omega) hp hs
          (fun hEq => heq3 hEq.symm)
    · apply evalClause_true_of_exists_true
      refine ⟨(headVar M input T t p, false), by simp, ?_⟩
      simp [evalLit]
      exact traceAssignment_headVar_false (trace := trace) hM (by omega) hp (fun hEq => heq2 hEq.symm)
  · apply evalClause_true_of_exists_true
    refine ⟨(stateVar M t q, false), by simp, ?_⟩
    simp [evalLit]
    exact traceAssignment_stateVar_false (trace := trace) hM (by omega) hq (fun hEq => heq1 hEq.symm)

theorem headContinuityClauses_sat_of_trace {M : Machine} (hM : M.Valid)
    {input : List Symbol} (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat}
    {trace : Nat → Config} (h0s : (trace 0).1 = M.start) (h0h : (trace 0).2.1 = 0)
    (h0t : ∀ p, tapeAt (trace 0).2.2 p = tapeAt input p)
    (hstep : ∀ t, t < T → Step M (trace t) (trace (t + 1))) :
    evalFormula (traceAssignment M input T trace) (headContinuityClauses M input T) = true := by
  apply evalFormula_true_of_forall
  intro cl hcl
  unfold headContinuityClauses at hcl
  obtain ⟨t, ht, hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_range] at ht
  obtain ⟨p, hp, hcl⟩ := List.mem_flatMap.mp hcl
  rw [List.mem_range] at hp
  rw [List.mem_map] at hcl
  obtain ⟨p'', hp'', rfl⟩ := hcl
  rw [List.mem_filter] at hp''
  obtain ⟨hp', hfar⟩ := hp''
  rw [List.mem_range] at hp'
  have hstep_t := hstep t (by omega)
  obtain ⟨q'', s'', mv, htr, hstate, hhead, htape⟩ := hstep_t
  have hmove : moveHead (trace t).2.1 mv ≤ (trace t).2.1 + 1 := by
    cases mv <;> simp [moveHead] <;> omega
  by_cases heq : (trace t).2.1 = p
  · rw [heq] at hmove
    have hmove2 : p - 1 ≤ moveHead p mv := by
      rw [← heq]; cases mv <;> simp [moveHead] <;> omega
    apply evalClause_true_of_exists_true
    refine ⟨(headVar M input T (t + 1) p'', false), by simp, ?_⟩
    simp [evalLit]
    exact traceAssignment_headVar_false (trace := trace) hM (by omega) hp'
      (by rw [hhead, heq]; rw [decide_eq_true_eq] at hfar; omega)
  · apply evalClause_true_of_exists_true
    refine ⟨(headVar M input T t p, false), by simp, ?_⟩
    simp [evalLit]
    exact traceAssignment_headVar_false (trace := trace) hM (by omega) hp (fun hEq => heq hEq.symm)

theorem encode_sat_of_acceptingTrace {M : Machine} (hM : M.Valid) {input : List Symbol}
    (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat}
    (htrace : AcceptingTrace M input T) :
    Satisfiable (encode M input T) := by
  obtain ⟨trace, h0s, h0h, h0t, hstep, hacc⟩ := htrace
  have ha := prefixClauses_sat_of_trace hM hinput h0s h0h h0t hstep hacc
  have htrans := transitionClauses_sat_of_trace hM hinput h0s h0h h0t hstep
  have hframe := frameClauses_sat_of_trace hM hinput h0s h0h h0t hstep
  have hcont := headContinuityClauses_sat_of_trace hM hinput h0s h0h h0t hstep
  refine ⟨traceAssignment M input T trace, ?_⟩
  unfold encode
  rw [evalFormula_append, evalFormula_append, evalFormula_append]
  rw [ha, htrans, hframe, hcont]; simp

/-- Cotas de longitud para combinadores de listas (núcleo). -/
theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {k : Nat}
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (f x).length ≤ k := h x (by simp)
      have h2 : (xs.flatMap f).length ≤ xs.length * k := ih (fun y hy => h y (by simp [hy]))
      calc (f x).length + (xs.flatMap f).length ≤ k + xs.length * k := Nat.add_le_add h1 h2
        _ = (xs.length + 1) * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_map_le {α β : Type} {l : List α} {f : α → β} :
    (l.map f).length = l.length := List.length_map _

theorem length_filter_le {α : Type} {l : List α} {p : α → Bool} :
    (l.filter p).length ≤ l.length := List.length_filter_le _ _

theorem exactlyOne_length_le {vars : List Nat} :
    (exactlyOne vars).length ≤ 1 + vars.length ^ 2 := by
  unfold exactlyOne
  -- The first summand is the singleton `[vars.map …]`, not a bare `map`:
  -- simplify its length to `vars.length` before using the `flatMap` bound.
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h2 : (vars.flatMap (fun v₁ => (vars.filter (fun v₂ => v₂ > v₁)).map
      (fun v₂ => [(v₁, false), (v₂, false)]))).length ≤ vars.length * vars.length := by
    apply length_flatMap_le
    intro v₁ _
    calc ((vars.filter (fun v₂ => v₂ > v₁)).map
          (fun v₂ => [(v₁, false), (v₂, false)])).length
        = (vars.filter (fun v₂ => v₂ > v₁)).length := List.length_map _
      _ ≤ vars.length := List.length_filter_le _ _
  rw [Nat.pow_two]
  omega

theorem stateClauses_length_le {M : Machine} {T : Nat} :
    (stateClauses M T).length ≤ (T + 1) * (1 + M.states.length ^ 2) := by
  unfold stateClauses
  calc ((List.range (T + 1)).flatMap (fun t => exactlyOne (M.states.map (stateVar M t)))).length
      ≤ (List.range (T + 1)).length * (1 + M.states.length ^ 2) := by
        apply length_flatMap_le
        intro t _
        have h := exactlyOne_length_le (vars := M.states.map (stateVar M t))
        rw [List.length_map] at h
        exact h
    _ = (T + 1) * (1 + M.states.length ^ 2) := by simp

theorem headClauses_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (headClauses M input T).length ≤ (T + 1) * (1 + (Pmax input T) ^ 2) := by
  unfold headClauses
  calc ((List.range (T + 1)).flatMap (fun t =>
        exactlyOne ((List.range (Pmax input T)).map (headVar M input T t)))).length
      ≤ (List.range (T + 1)).length * (1 + (Pmax input T) ^ 2) := by
        apply length_flatMap_le
        intro t _
        have h := exactlyOne_length_le (vars := (List.range (Pmax input T)).map (headVar M input T t))
        rw [List.length_map, List.length_range] at h
        exact h
    _ = (T + 1) * (1 + (Pmax input T) ^ 2) := by simp

theorem symClauses_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (symClauses M input T).length ≤
      (T + 1) * Pmax input T * (1 + M.symbols.length ^ 2) := by
  unfold symClauses
  calc ((List.range (T + 1)).flatMap (fun t =>
        (List.range (Pmax input T)).flatMap (fun p =>
          exactlyOne (M.symbols.map (symVar M input T t p))))).length
      ≤ (List.range (T + 1)).length * (Pmax input T * (1 + M.symbols.length ^ 2)) := by
        apply length_flatMap_le
        intro t _
        calc ((List.range (Pmax input T)).flatMap (fun p =>
              exactlyOne (M.symbols.map (symVar M input T t p)))).length
            ≤ (List.range (Pmax input T)).length * (1 + M.symbols.length ^ 2) := by
              apply length_flatMap_le
              intro p _
              have h := exactlyOne_length_le (vars := M.symbols.map (symVar M input T t p))
              rw [List.length_map] at h
              exact h
          _ = Pmax input T * (1 + M.symbols.length ^ 2) := by simp
    _ = (T + 1) * Pmax input T * (1 + M.symbols.length ^ 2) := by simp [Nat.mul_assoc]

-- Remaining families: each bound is a product of the sizes of the
-- finite ranges enumerated by the family.  Together with the three
-- bounds above they give the polynomial-size statement for `encode`:
-- the size is polynomial in `T`, `Pmax input T` and the (fixed)
-- machine sizes `M.states.length` / `M.symbols.length`.  See
-- `notes/11-auditoria-modelos.md` for what is and is not claimed.

theorem initialClauses_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (initialClauses M input T).length ≤ 2 + input.length + (T + 1) := by
  unfold initialClauses
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hflat : ((List.range input.length).flatMap
        (fun p => [[(symVar M input T 0 p (tapeAt input p), true)]])).length
      ≤ input.length := by
    calc ((List.range input.length).flatMap
          (fun p => [[(symVar M input T 0 p (tapeAt input p), true)]])).length
        ≤ (List.range input.length).length * 1 :=
          length_flatMap_le (fun _ _ => by simp)
      _ = input.length := by simp
  have hmap : ((List.range' input.length (T + 1)).map
        (fun p => [(symVar M input T 0 p 0, true)])).length = T + 1 := by
    rw [List.length_map, List.length_range']
  omega

theorem acceptClauses_length_le {M : Machine} {T : Nat} :
    (acceptClauses M T).length ≤ 1 := by simp [acceptClauses]

theorem transitionClauses_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (transitionClauses M input T).length ≤
      T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2 := by
  unfold transitionClauses
  calc ((List.range T).flatMap (fun t =>
        M.states.flatMap (fun q =>
          M.symbols.flatMap (fun s =>
            (List.range (Pmax input T)).flatMap (fun p =>
              M.states.flatMap (fun q' =>
                M.symbols.flatMap (fun s' =>
                  ((List.range (Pmax input T)).filter
                    (fun p' => !hasTransitionB M q s q' s' p p')).map
                    (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                      (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                      (symVar M input T (t + 1) p s', false),
                      (headVar M input T (t + 1) p', false)])))))))).length
      ≤ (List.range T).length * (M.states.length * (M.symbols.length *
          (Pmax input T * (M.states.length * (M.symbols.length * Pmax input T))))) := by
        apply length_flatMap_le; intro t _
        calc (M.states.flatMap (fun q =>
              M.symbols.flatMap (fun s =>
                (List.range (Pmax input T)).flatMap (fun p =>
                  M.states.flatMap (fun q' =>
                    M.symbols.flatMap (fun s' =>
                      ((List.range (Pmax input T)).filter
                        (fun p' => !hasTransitionB M q s q' s' p p')).map
                        (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                          (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                          (symVar M input T (t + 1) p s', false),
                          (headVar M input T (t + 1) p', false)]))))))).length
            ≤ M.states.length * (M.symbols.length *
                (Pmax input T * (M.states.length * (M.symbols.length * Pmax input T)))) := by
              apply length_flatMap_le; intro q _
              calc (M.symbols.flatMap (fun s =>
                    (List.range (Pmax input T)).flatMap (fun p =>
                      M.states.flatMap (fun q' =>
                        M.symbols.flatMap (fun s' =>
                          ((List.range (Pmax input T)).filter
                            (fun p' => !hasTransitionB M q s q' s' p p')).map
                            (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                              (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                              (symVar M input T (t + 1) p s', false),
                              (headVar M input T (t + 1) p', false)])))))).length
                  ≤ M.symbols.length * (Pmax input T *
                      (M.states.length * (M.symbols.length * Pmax input T))) := by
                    apply length_flatMap_le; intro s _
                    calc ((List.range (Pmax input T)).flatMap (fun p =>
                          M.states.flatMap (fun q' =>
                            M.symbols.flatMap (fun s' =>
                              ((List.range (Pmax input T)).filter
                                (fun p' => !hasTransitionB M q s q' s' p p')).map
                                (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                                  (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                                  (symVar M input T (t + 1) p s', false),
                                  (headVar M input T (t + 1) p', false)]))))).length
                        ≤ (List.range (Pmax input T)).length *
                            (M.states.length * (M.symbols.length * Pmax input T)) := by
                          apply length_flatMap_le; intro p _
                          calc (M.states.flatMap (fun q' =>
                                M.symbols.flatMap (fun s' =>
                                  ((List.range (Pmax input T)).filter
                                    (fun p' => !hasTransitionB M q s q' s' p p')).map
                                    (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                                      (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                                      (symVar M input T (t + 1) p s', false),
                                      (headVar M input T (t + 1) p', false)])))).length
                              ≤ M.states.length * (M.symbols.length * Pmax input T) := by
                                apply length_flatMap_le; intro q' _
                                calc (M.symbols.flatMap (fun s' =>
                                      ((List.range (Pmax input T)).filter
                                        (fun p' => !hasTransitionB M q s q' s' p p')).map
                                        (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                                          (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                                          (symVar M input T (t + 1) p s', false),
                                          (headVar M input T (t + 1) p', false)]))).length
                                    ≤ M.symbols.length * Pmax input T := by
                                      apply length_flatMap_le; intro s' _
                                      rw [List.length_map]
                                      exact Nat.le_trans (List.length_filter_le _ _)
                                        (by simp [List.length_range])
                                  _ = M.symbols.length * Pmax input T := rfl
                            _ = M.states.length * (M.symbols.length * Pmax input T) := rfl
                      _ = Pmax input T * (M.states.length * (M.symbols.length * Pmax input T)) := by
                          simp [List.length_range]
                _ = M.symbols.length * (Pmax input T *
                    (M.states.length * (M.symbols.length * Pmax input T))) := rfl
          _ = M.states.length * (M.symbols.length *
              (Pmax input T * (M.states.length * (M.symbols.length * Pmax input T)))) := rfl
    _ = T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2 := by
        rw [List.length_range, Nat.pow_two, Nat.pow_two, Nat.pow_two]
        ac_rfl

theorem frameClauses_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (frameClauses M input T).length ≤
      T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2 := by
  unfold frameClauses
  calc ((List.range T).flatMap (fun t =>
        M.states.flatMap (fun q =>
          M.symbols.flatMap (fun s =>
            (List.range (Pmax input T)).flatMap (fun p =>
              ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).flatMap (fun p' =>
                M.symbols.map (fun s' =>
                  [(stateVar M t q, false), (headVar M input T t p, false),
                    (symVar M input T t p s, false), (symVar M input T t p' s', false),
                    (symVar M input T (t + 1) p' s', true)]))))))).length
      ≤ (List.range T).length * (M.states.length * (M.symbols.length *
          (Pmax input T * (Pmax input T * M.symbols.length)))) := by
        apply length_flatMap_le; intro t _
        calc (M.states.flatMap (fun q =>
              M.symbols.flatMap (fun s =>
                (List.range (Pmax input T)).flatMap (fun p =>
                  ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).flatMap (fun p' =>
                    M.symbols.map (fun s' =>
                      [(stateVar M t q, false), (headVar M input T t p, false),
                        (symVar M input T t p s, false), (symVar M input T t p' s', false),
                        (symVar M input T (t + 1) p' s', true)])))))).length
            ≤ M.states.length * (M.symbols.length *
                (Pmax input T * (Pmax input T * M.symbols.length))) := by
              apply length_flatMap_le; intro q _
              calc (M.symbols.flatMap (fun s =>
                    (List.range (Pmax input T)).flatMap (fun p =>
                      ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).flatMap (fun p' =>
                        M.symbols.map (fun s' =>
                          [(stateVar M t q, false), (headVar M input T t p, false),
                            (symVar M input T t p s, false), (symVar M input T t p' s', false),
                            (symVar M input T (t + 1) p' s', true)]))))).length
                  ≤ M.symbols.length * (Pmax input T * (Pmax input T * M.symbols.length)) := by
                    apply length_flatMap_le; intro s _
                    calc ((List.range (Pmax input T)).flatMap (fun p =>
                          ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).flatMap (fun p' =>
                            M.symbols.map (fun s' =>
                              [(stateVar M t q, false), (headVar M input T t p, false),
                                (symVar M input T t p s, false), (symVar M input T t p' s', false),
                                (symVar M input T (t + 1) p' s', true)])))).length
                        ≤ (List.range (Pmax input T)).length * (Pmax input T * M.symbols.length) := by
                          apply length_flatMap_le; intro p _
                          calc (((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).flatMap (fun p' =>
                                M.symbols.map (fun s' =>
                                  [(stateVar M t q, false), (headVar M input T t p, false),
                                    (symVar M input T t p s, false), (symVar M input T t p' s', false),
                                    (symVar M input T (t + 1) p' s', true)]))).length
                              ≤ ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).length *
                                  M.symbols.length := by
                                apply length_flatMap_le; intro p' _
                                rw [List.length_map]
                                exact Nat.le_refl _
                            _ ≤ Pmax input T * M.symbols.length := by
                                apply Nat.mul_le_mul_right
                                exact Nat.le_trans (List.length_filter_le _ _)
                                  (by simp [List.length_range])
                        _ = Pmax input T * (Pmax input T * M.symbols.length) := by
                            simp [List.length_range]
                _ = M.symbols.length * (Pmax input T * (Pmax input T * M.symbols.length)) := rfl
          _ = M.states.length * (M.symbols.length *
              (Pmax input T * (Pmax input T * M.symbols.length))) := rfl
    _ = T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2 := by
        rw [List.length_range, Nat.pow_two, Nat.pow_two]
        ac_rfl

theorem headContinuityClauses_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (headContinuityClauses M input T).length ≤ T * Pmax input T ^ 2 := by
  unfold headContinuityClauses
  calc ((List.range T).flatMap (fun t =>
        (List.range (Pmax input T)).flatMap (fun p =>
          ((List.range (Pmax input T)).filter (fun p' => p' < p - 1 ∨ p < p' - 1)).map
            (fun p' => [(headVar M input T t p, false), (headVar M input T (t + 1) p', false)])))).length
      ≤ (List.range T).length * (Pmax input T * Pmax input T) := by
        apply length_flatMap_le; intro t _
        calc ((List.range (Pmax input T)).flatMap (fun p =>
              ((List.range (Pmax input T)).filter (fun p' => p' < p - 1 ∨ p < p' - 1)).map
                (fun p' => [(headVar M input T t p, false), (headVar M input T (t + 1) p', false)]))).length
            ≤ (List.range (Pmax input T)).length * Pmax input T := by
              apply length_flatMap_le; intro p _
              rw [List.length_map]
              exact Nat.le_trans (List.length_filter_le _ _) (by simp [List.length_range])
          _ = Pmax input T * Pmax input T := by simp [List.length_range]
    _ = T * Pmax input T ^ 2 := by
        rw [List.length_range, Nat.pow_two]

/-- Cota de tamaño de la codificación completa.  Es polinómica en
    `T`, `Pmax input T` y los tamaños fijos de la máquina; con una
    cota polinómica para `T` en la longitud de la entrada (como en
    `NP_Language`) y `M` fija, esto da una cota polinómica en la
    longitud de la entrada. -/
theorem encode_length_le {M : Machine} {input : List Symbol} {T : Nat} :
    (encode M input T).length ≤
      (T + 1) * (1 + M.states.length ^ 2) +
      (T + 1) * (1 + Pmax input T ^ 2) +
      (T + 1) * Pmax input T * (1 + M.symbols.length ^ 2) +
      (2 + input.length + (T + 1)) + 1 +
      T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2 +
      T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2 +
      T * Pmax input T ^ 2 := by
  have h1 := stateClauses_length_le (M := M) (T := T)
  have h2 := headClauses_length_le (M := M) (input := input) (T := T)
  have h3 := symClauses_length_le (M := M) (input := input) (T := T)
  have h4 := initialClauses_length_le (M := M) (input := input) (T := T)
  have h5 := acceptClauses_length_le (M := M) (T := T)
  have h6 := transitionClauses_length_le (M := M) (input := input) (T := T)
  have h7 := frameClauses_length_le (M := M) (input := input) (T := T)
  have h8 := headContinuityClauses_length_le (M := M) (input := input) (T := T)
  unfold encode
  simp only [List.length_append]
  omega

end PvsNP

