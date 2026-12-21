-- CookLevinLiteralBound: cota polinomica del numero total de
-- literales de encode. encodeSym_length reduce la longitud de
-- encodeSym a la suma de longitudes de clausulas (mas un
-- separador por clausula); encode_length_le_pow acota solo el
-- numero de clausulas, no el numero de literales. Aqui se acota
-- totalLiterals por familia y se colapsa a C * (n + 1) ^ K con
-- T <= (n + 1) ^ k, cerrando el subobjetivo 1 del capstone
-- (CookLevinCapstone). Sin Mathlib salvo ring.

import Mathlib.Tactic.Ring

import Formalization.CookLevinAlgebra
import Formalization.CookLevinEfficiency

namespace PvsNP

/-- Suma de una lista de naturales acotada por su longitud por n. -/
theorem sum_le_mul_length {l : List Nat} {n : Nat}
    (h : ∀ x ∈ l, x ≤ n) : l.sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons, List.length_cons]
    calc a + as.sum ≤ n + as.length * n :=
        Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
      _ = (as.length + 1) * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Numero total de literales de una formula. -/
def totalLiterals (φ : List (List Lit)) : Nat := (φ.map List.length).sum

theorem totalLiterals_append {φ ψ : List (List Lit)} :
    totalLiterals (φ ++ ψ) = totalLiterals φ + totalLiterals ψ := by
  simp [totalLiterals, List.map_append, List.sum_append]

theorem totalLiterals_flatMap {α : Type} {l : List α} {f : α → List (List Lit)} :
    totalLiterals (l.flatMap f) = List.sum (l.map (fun a => totalLiterals (f a))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, totalLiterals_append, ih, List.map_cons, List.sum_cons]

/-- exactlyOne: la primera clausula tiene vars.length literales y
    cada par produce una clausula de 2 literales, con a lo sumo
    vars.length pares por v1. -/
theorem exactlyOne_totalLiterals_le {vars : List Nat} :
    totalLiterals (exactlyOne vars) ≤ vars.length + 2 * (vars.length * vars.length) := by
  have h1 : totalLiterals [vars.map (fun v => (v, true))] = vars.length := by
    simp [totalLiterals]
  have hinner : ∀ v₁ : Nat,
      totalLiterals ((vars.filter (fun v₂ => v₂ > v₁)).map
        (fun v₂ => [(v₁, false), (v₂, false)])) ≤ 2 * vars.length := by
    intro v₁
    have hcl : ∀ cl ∈ (vars.filter (fun v₂ => v₂ > v₁)).map
        (fun v₂ => [(v₁, false), (v₂, false)]), cl.length ≤ 2 := by
      intro cl hcl
      rw [List.mem_map] at hcl
      obtain ⟨v₂, _hv₂, rfl⟩ := hcl
      rfl
    have hcl' : ∀ x ∈ ((vars.filter (fun v₂ => v₂ > v₁)).map
        (fun v₂ => [(v₁, false), (v₂, false)])).map List.length, x ≤ 2 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨cl, hcl_mem, rfl⟩ := hx
      exact hcl cl hcl_mem
    calc totalLiterals ((vars.filter (fun v₂ => v₂ > v₁)).map
          (fun v₂ => [(v₁, false), (v₂, false)]))
        = List.sum (((vars.filter (fun v₂ => v₂ > v₁)).map
            (fun v₂ => [(v₁, false), (v₂, false)])).map List.length) := rfl
      _ ≤ (((vars.filter (fun v₂ => v₂ > v₁)).map
            (fun v₂ => [(v₁, false), (v₂, false)])).map List.length).length * 2 :=
          sum_le_mul_length hcl'
      _ = (vars.filter (fun v₂ => v₂ > v₁)).length * 2 := by
          rw [List.length_map, List.length_map]
      _ ≤ vars.length * 2 :=
          Nat.mul_le_mul (List.length_filter_le _ _) (Nat.le_refl _)
      _ = 2 * vars.length := Nat.mul_comm _ _
  have h2 : totalLiterals (vars.flatMap (fun v₁ =>
        (vars.filter (fun v₂ => v₂ > v₁)).map (fun v₂ => [(v₁, false), (v₂, false)]))) ≤
      2 * (vars.length * vars.length) := by
    rw [totalLiterals_flatMap]
    calc List.sum (vars.map (fun v₁ => totalLiterals
          ((vars.filter (fun v₂ => v₂ > v₁)).map
            (fun v₂ => [(v₁, false), (v₂, false)]))))
        ≤ (vars.map (fun v₁ => totalLiterals
            ((vars.filter (fun v₂ => v₂ > v₁)).map
              (fun v₂ => [(v₁, false), (v₂, false)])))).length * (2 * vars.length) := by
          refine sum_le_mul_length (fun x hx => ?_)
          rw [List.mem_map] at hx
          obtain ⟨v₁, _hv₁, rfl⟩ := hx
          exact hinner v₁
      _ = vars.length * (2 * vars.length) := by rw [List.length_map]
      _ = 2 * (vars.length * vars.length) := by ac_rfl
  unfold exactlyOne
  rw [totalLiterals_append, h1]
  exact Nat.add_le_add (Nat.le_refl _) h2

theorem stateClauses_totalLiterals_le {M : Machine} {T : Nat} :
    totalLiterals (stateClauses M T) ≤
      (T + 1) * (M.states.length + 2 * (M.states.length * M.states.length)) := by
  unfold stateClauses
  rw [totalLiterals_flatMap]
  calc List.sum ((List.range (T + 1)).map
        (fun t => totalLiterals (exactlyOne (M.states.map (stateVar M t)))))
      ≤ ((List.range (T + 1)).map
            (fun t => totalLiterals (exactlyOne (M.states.map (stateVar M t))))).length *
          (M.states.length + 2 * (M.states.length * M.states.length)) := by
        refine sum_le_mul_length (fun x hx => ?_)
        rw [List.mem_map] at hx
        obtain ⟨t, _ht, rfl⟩ := hx
        have h := exactlyOne_totalLiterals_le (vars := M.states.map (stateVar M t))
        rwa [List.length_map] at h
    _ = (List.range (T + 1)).length *
          (M.states.length + 2 * (M.states.length * M.states.length)) := by
        rw [List.length_map]
    _ = (T + 1) * (M.states.length + 2 * (M.states.length * M.states.length)) := by
        rw [List.length_range]

theorem headClauses_totalLiterals_le {M : Machine} {input : List Symbol} {T : Nat} :
    totalLiterals (headClauses M input T) ≤
      (T + 1) * (Pmax input T + 2 * (Pmax input T * Pmax input T)) := by
  unfold headClauses
  rw [totalLiterals_flatMap]
  calc List.sum ((List.range (T + 1)).map
        (fun t => totalLiterals (exactlyOne ((List.range (Pmax input T)).map
          (headVar M input T t)))))
      ≤ ((List.range (T + 1)).map
            (fun t => totalLiterals (exactlyOne ((List.range (Pmax input T)).map
              (headVar M input T t))))).length *
          (Pmax input T + 2 * (Pmax input T * Pmax input T)) := by
        refine sum_le_mul_length (fun x hx => ?_)
        rw [List.mem_map] at hx
        obtain ⟨t, _ht, rfl⟩ := hx
        have h := exactlyOne_totalLiterals_le
          (vars := (List.range (Pmax input T)).map (headVar M input T t))
        rwa [List.length_map, List.length_range] at h
    _ = (List.range (T + 1)).length *
          (Pmax input T + 2 * (Pmax input T * Pmax input T)) := by
        rw [List.length_map]
    _ = (T + 1) * (Pmax input T + 2 * (Pmax input T * Pmax input T)) := by
        rw [List.length_range]

theorem symClauses_totalLiterals_le {M : Machine} {input : List Symbol} {T : Nat} :
    totalLiterals (symClauses M input T) ≤
      (T + 1) * (Pmax input T *
        (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) := by
  unfold symClauses
  rw [totalLiterals_flatMap]
  calc List.sum ((List.range (T + 1)).map (fun t => totalLiterals
        ((List.range (Pmax input T)).flatMap (fun p =>
          exactlyOne (M.symbols.map (symVar M input T t p))))))
      ≤ ((List.range (T + 1)).map (fun t => totalLiterals
            ((List.range (Pmax input T)).flatMap (fun p =>
              exactlyOne (M.symbols.map (symVar M input T t p)))))).length *
          (Pmax input T *
            (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) := by
        refine sum_le_mul_length (fun x hx => ?_)
        rw [List.mem_map] at hx
        obtain ⟨t, _ht, rfl⟩ := hx
        rw [totalLiterals_flatMap]
        calc List.sum ((List.range (Pmax input T)).map (fun p => totalLiterals
              (exactlyOne (M.symbols.map (symVar M input T t p)))))
            ≤ ((List.range (Pmax input T)).map (fun p => totalLiterals
                (exactlyOne (M.symbols.map (symVar M input T t p))))).length *
                (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) := by
              refine sum_le_mul_length (fun y hy => ?_)
              rw [List.mem_map] at hy
              obtain ⟨p, _hp, rfl⟩ := hy
              have h := exactlyOne_totalLiterals_le
                (vars := M.symbols.map (symVar M input T t p))
              rwa [List.length_map] at h
          _ = (List.range (Pmax input T)).length *
                (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) := by
              rw [List.length_map]
          _ = Pmax input T *
                (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) := by
              rw [List.length_range]
    _ = (List.range (T + 1)).length * (Pmax input T *
        (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) := by
        rw [List.length_map]
    _ = (T + 1) * (Pmax input T *
        (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) := by
        rw [List.length_range]

/-- Toda clausula de initialClauses es un singleton. -/
theorem initialClauses_clause_length_le {M : Machine} {input : List Symbol}
    {T : Nat} {cl : List Lit} (hcl : cl ∈ initialClauses M input T) :
    cl.length ≤ 1 := by
  unfold initialClauses at hcl
  rcases List.mem_append.mp hcl with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; rfl
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; rfl
        · simp at h
    · rcases List.mem_flatMap.mp h with ⟨p, _hp, h⟩
      rcases List.mem_cons.mp h with h | h
      · rw [h]; rfl
      · simp at h
  · rcases List.mem_map.mp h with ⟨p, _hp, h⟩
    rw [← h]; rfl

theorem initialClauses_totalLiterals_le {M : Machine} {input : List Symbol}
    {T : Nat} :
    totalLiterals (initialClauses M input T) ≤ 2 + input.length + (T + 1) := by
  unfold totalLiterals
  calc List.sum ((initialClauses M input T).map List.length)
      ≤ ((initialClauses M input T).map List.length).length * 1 :=
        sum_le_mul_length (fun x hx => by
          rw [List.mem_map] at hx
          obtain ⟨cl, hcl, rfl⟩ := hx
          exact initialClauses_clause_length_le hcl)
    _ = (initialClauses M input T).length * 1 := by rw [List.length_map]
    _ ≤ (2 + input.length + (T + 1)) * 1 :=
        Nat.mul_le_mul initialClauses_length_le (Nat.le_refl _)
    _ = 2 + input.length + (T + 1) := by rw [Nat.mul_one]

theorem acceptClauses_totalLiterals_le {M : Machine} {T : Nat} :
    totalLiterals (acceptClauses M T) ≤ 1 := by
  simp [totalLiterals, acceptClauses]

theorem transitionClauses_clause_length_le {M : Machine} {input : List Symbol}
    {T : Nat} {cl : List Lit} (hcl : cl ∈ transitionClauses M input T) :
    cl.length ≤ 6 := by
  simp only [transitionClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
  obtain ⟨t, _ht, hcl⟩ := hcl
  obtain ⟨q, _hq, hcl⟩ := hcl
  obtain ⟨s, _hs, hcl⟩ := hcl
  obtain ⟨p, _hp, hcl⟩ := hcl
  obtain ⟨q', _hq', hcl⟩ := hcl
  obtain ⟨s', _hs', hcl⟩ := hcl
  obtain ⟨p', ⟨_hp', _hfilter⟩, rfl⟩ := hcl
  rfl

theorem transitionClauses_totalLiterals_le {M : Machine} {input : List Symbol}
    {T : Nat} :
    totalLiterals (transitionClauses M input T) ≤
      6 * (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2) := by
  unfold totalLiterals
  calc List.sum ((transitionClauses M input T).map List.length)
      ≤ ((transitionClauses M input T).map List.length).length * 6 :=
        sum_le_mul_length (fun x hx => by
          rw [List.mem_map] at hx
          obtain ⟨cl, hcl, rfl⟩ := hx
          exact transitionClauses_clause_length_le hcl)
    _ = (transitionClauses M input T).length * 6 := by rw [List.length_map]
    _ ≤ (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2) * 6 :=
        Nat.mul_le_mul transitionClauses_length_le (Nat.le_refl _)
    _ = 6 * (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2) := by
        rw [Nat.mul_comm]

theorem frameClauses_clause_length_le {M : Machine} {input : List Symbol}
    {T : Nat} {cl : List Lit} (hcl : cl ∈ frameClauses M input T) :
    cl.length ≤ 5 := by
  simp only [frameClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
  obtain ⟨t, _ht, hcl⟩ := hcl
  obtain ⟨q, _hq, hcl⟩ := hcl
  obtain ⟨s, _hs, hcl⟩ := hcl
  obtain ⟨p, _hp, hcl⟩ := hcl
  obtain ⟨p', ⟨_hp', _hfilter⟩, hcl⟩ := hcl
  obtain ⟨s', _hs', rfl⟩ := hcl
  rfl

theorem frameClauses_totalLiterals_le {M : Machine} {input : List Symbol}
    {T : Nat} :
    totalLiterals (frameClauses M input T) ≤
      5 * (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2) := by
  unfold totalLiterals
  calc List.sum ((frameClauses M input T).map List.length)
      ≤ ((frameClauses M input T).map List.length).length * 5 :=
        sum_le_mul_length (fun x hx => by
          rw [List.mem_map] at hx
          obtain ⟨cl, hcl, rfl⟩ := hx
          exact frameClauses_clause_length_le hcl)
    _ = (frameClauses M input T).length * 5 := by rw [List.length_map]
    _ ≤ (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2) * 5 :=
        Nat.mul_le_mul frameClauses_length_le (Nat.le_refl _)
    _ = 5 * (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2) := by
        rw [Nat.mul_comm]

theorem headContinuityClauses_clause_length_le {M : Machine} {input : List Symbol}
    {T : Nat} {cl : List Lit} (hcl : cl ∈ headContinuityClauses M input T) :
    cl.length ≤ 2 := by
  simp only [headContinuityClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
  obtain ⟨t, _ht, hcl⟩ := hcl
  obtain ⟨p, _hp, hcl⟩ := hcl
  obtain ⟨p', ⟨_hp', _hfilter⟩, rfl⟩ := hcl
  rfl

theorem headContinuityClauses_totalLiterals_le {M : Machine} {input : List Symbol}
    {T : Nat} :
    totalLiterals (headContinuityClauses M input T) ≤ 2 * (T * Pmax input T ^ 2) := by
  unfold totalLiterals
  calc List.sum ((headContinuityClauses M input T).map List.length)
      ≤ ((headContinuityClauses M input T).map List.length).length * 2 :=
        sum_le_mul_length (fun x hx => by
          rw [List.mem_map] at hx
          obtain ⟨cl, hcl, rfl⟩ := hx
          exact headContinuityClauses_clause_length_le hcl)
    _ = (headContinuityClauses M input T).length * 2 := by rw [List.length_map]
    _ ≤ (T * Pmax input T ^ 2) * 2 :=
        Nat.mul_le_mul headContinuityClauses_length_le (Nat.le_refl _)
    _ = 2 * (T * Pmax input T ^ 2) := by rw [Nat.mul_comm]

theorem encode_totalLiterals_le {M : Machine} {input : List Symbol} {T : Nat} :
    totalLiterals (encode M input T) ≤
      (T + 1) * (M.states.length + 2 * (M.states.length * M.states.length)) +
      (T + 1) * (Pmax input T + 2 * (Pmax input T * Pmax input T)) +
      (T + 1) * (Pmax input T *
        (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) +
      (2 + input.length + (T + 1)) + 1 +
      6 * (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2) +
      5 * (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2) +
      2 * (T * Pmax input T ^ 2) := by
  rw [encode]
  simp only [totalLiterals_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      stateClauses_totalLiterals_le headClauses_totalLiterals_le)
      symClauses_totalLiterals_le) initialClauses_totalLiterals_le)
    acceptClauses_totalLiterals_le) transitionClauses_totalLiterals_le)
    frameClauses_totalLiterals_le) headContinuityClauses_totalLiterals_le


/-- La longitud de encodeSym es totalLiterals mas el numero de
    clausulas (un separador 0 por clausula). -/
theorem encodeSym_length_eq {M : Machine} {input : List Symbol} {T : Nat} :
    (encodeSym M input T).length =
      totalLiterals (encode M input T) + (encode M input T).length := by
  have hgen : ∀ φ : List (List Lit),
      List.sum ((φ.map (fun cl => cl.length + 1))) =
        List.sum (φ.map List.length) + φ.length := by
    intro φ
    induction φ with
    | nil => rfl
    | cons cl rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        List.length_cons]
      omega
  rw [encodeSym_length, hgen]
  rfl

/-- Cota polinomica de la longitud de encodeSym bajo la hipotesis
    de NP_Language: si T <= (n + 1) ^ k, la longitud de la
    serializacion es <= C * (n + 1) ^ (3 * (k + 1)) con C explicita
    en los tamanos de M. Cierra el subobjetivo 1 del capstone. -/
theorem encodeSym_length_le_poly {M : Machine} {input : List Symbol} {T k : Nat}
    (hT : T ≤ (input.length + 1) ^ k) :
    ∃ C K, (encodeSym M input T).length ≤ C * (input.length + 1) ^ K := by
  have hB1 : (1 : Nat) ≤ (input.length + 1) ^ (k + 1) :=
    Nat.one_le_pow _ _ (Nat.zero_lt_succ _)
  have hnB : input.length + 1 ≤ (input.length + 1) ^ (k + 1) := by
    nth_rewrite 1 [← Nat.pow_one (input.length + 1)]
    exact Nat.pow_le_pow_right (n := input.length + 1) (Nat.zero_lt_succ _)
      (Nat.le_add_left 1 k)
  have hT' : T ≤ (input.length + 1) ^ (k + 1) :=
    Nat.le_trans hT (Nat.pow_le_pow_right (n := input.length + 1) (Nat.zero_lt_succ _)
      (Nat.le_succ k))
  have hP : Pmax input T ≤ 3 * (input.length + 1) ^ (k + 1) := by
    show input.length + T + 1 ≤ 3 * (input.length + 1) ^ (k + 1)
    omega
  have hB2 : (input.length + 1) ^ (k + 1) ≤ ((input.length + 1) ^ (k + 1)) ^ 3 :=
    Nat.le_self_pow (n := 3) (by omega) ((input.length + 1) ^ (k + 1))
  have hB3 : (1 : Nat) ≤ ((input.length + 1) ^ (k + 1)) ^ 3 :=
    Nat.one_le_pow _ _ (Nat.pow_pos (Nat.zero_lt_succ _))
  have hBB : (input.length + 1) ^ (k + 1) ≤ ((input.length + 1) ^ (k + 1)) ^ 2 :=
    Nat.le_self_pow (n := 2) (by omega) ((input.length + 1) ^ (k + 1))
  have h1 : (T + 1) * (M.states.length + 2 * (M.states.length * M.states.length)) ≤
      (2 * (M.states.length + 2 * (M.states.length * M.states.length))) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (M.states.length + 2 * (M.states.length * M.states.length))
        ≤ (2 * (input.length + 1) ^ (k + 1)) *
            (M.states.length + 2 * (M.states.length * M.states.length)) :=
          Nat.mul_le_mul (by omega) (Nat.le_refl _)
      _ ≤ (2 * ((input.length + 1) ^ (k + 1)) ^ 3) *
            (M.states.length + 2 * (M.states.length * M.states.length)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) hB2) (Nat.le_refl _)
      _ = (2 * (M.states.length + 2 * (M.states.length * M.states.length))) *
            ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
  have h2 : (T + 1) * (Pmax input T + 2 * (Pmax input T * Pmax input T)) ≤
      42 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (Pmax input T + 2 * (Pmax input T * Pmax input T))
        ≤ (2 * (input.length + 1) ^ (k + 1)) *
            (3 * (input.length + 1) ^ (k + 1) + 2 * (3 * (input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul (by omega)
            (Nat.add_le_add hP (Nat.mul_le_mul (Nat.le_refl 2)
              (by rw [Nat.pow_two]; exact Nat.mul_le_mul hP hP)))
      _ ≤ (2 * (input.length + 1) ^ (k + 1)) * (21 * ((input.length + 1) ^ (k + 1)) ^ 2) := by
          apply Nat.mul_le_mul (Nat.le_refl _)
          rw [show (3 * (input.length + 1) ^ (k + 1)) ^ 2 =
            9 * ((input.length + 1) ^ (k + 1)) ^ 2 from by ring]
          omega
      _ = 42 * ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
  have h3 : (T + 1) * (Pmax input T *
        (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) ≤
      (6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (Pmax input T *
          (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)))
        ≤ (2 * (input.length + 1) ^ (k + 1)) *
            ((3 * (input.length + 1) ^ (k + 1)) *
              (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hP (Nat.le_refl _))
      _ = (6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) *
            ((input.length + 1) ^ (k + 1)) ^ 2 := by ring
      _ ≤ (6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) *
            ((input.length + 1) ^ (k + 1)) ^ 3 :=
          Nat.mul_le_mul (Nat.le_refl _)
            (Nat.pow_le_pow_right (n := (input.length + 1) ^ (k + 1)) (i := 2) (j := 3)
              (Nat.pow_pos (Nat.zero_lt_succ _)) (by omega))
  have h4 : 2 + input.length + (T + 1) ≤ 4 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc 2 + input.length + (T + 1) ≤ 4 * (input.length + 1) ^ (k + 1) := by omega
      _ ≤ 4 * ((input.length + 1) ^ (k + 1)) ^ 3 :=
          Nat.mul_le_mul (Nat.le_refl 4) hB2
  have h5 : (1 : Nat) ≤ 1 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    rw [Nat.one_mul]; exact hB3
  have h6 : 6 * (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2) ≤
      (54 * (M.states.length ^ 2 * M.symbols.length ^ 2)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc 6 * (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2)
        ≤ 6 * ((input.length + 1) ^ (k + 1) * M.states.length ^ 2 *
            M.symbols.length ^ 2 * (3 * (input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul (Nat.le_refl 6)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT' (Nat.le_refl _))
              (Nat.le_refl _)) (Nat.pow_le_pow_left hP 2))
      _ = (54 * (M.states.length ^ 2 * M.symbols.length ^ 2)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
  have h7 : 5 * (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2) ≤
      (45 * (M.states.length * M.symbols.length ^ 2)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc 5 * (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2)
        ≤ 5 * ((input.length + 1) ^ (k + 1) * M.states.length *
            M.symbols.length ^ 2 * (3 * (input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul (Nat.le_refl 5)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT' (Nat.le_refl _))
              (Nat.le_refl _)) (Nat.pow_le_pow_left hP 2))
      _ = (45 * (M.states.length * M.symbols.length ^ 2)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
  have h8 : 2 * (T * Pmax input T ^ 2) ≤ 18 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc 2 * (T * Pmax input T ^ 2)
        ≤ 2 * ((input.length + 1) ^ (k + 1) * (3 * (input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul (Nat.le_refl 2)
            (Nat.mul_le_mul hT' (Nat.pow_le_pow_left hP 2))
      _ = 18 * ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
  have htot : totalLiterals (encode M input T) ≤
      (2 * (M.states.length + 2 * (M.states.length * M.states.length)) + 42 +
        6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) + 4 + 1 +
        54 * (M.states.length ^ 2 * M.symbols.length ^ 2) +
        45 * (M.states.length * M.symbols.length ^ 2) + 18) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc totalLiterals (encode M input T)
        ≤ (T + 1) * (M.states.length + 2 * (M.states.length * M.states.length)) +
          (T + 1) * (Pmax input T + 2 * (Pmax input T * Pmax input T)) +
          (T + 1) * (Pmax input T *
            (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) +
          (2 + input.length + (T + 1)) + 1 +
          6 * (T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2) +
          5 * (T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2) +
          2 * (T * Pmax input T ^ 2) := encode_totalLiterals_le
      _ ≤ (2 * (M.states.length + 2 * (M.states.length * M.states.length))) *
            ((input.length + 1) ^ (k + 1)) ^ 3 +
          42 * ((input.length + 1) ^ (k + 1)) ^ 3 +
          (6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length))) *
            ((input.length + 1) ^ (k + 1)) ^ 3 +
          4 * ((input.length + 1) ^ (k + 1)) ^ 3 +
          1 * ((input.length + 1) ^ (k + 1)) ^ 3 +
          (54 * (M.states.length ^ 2 * M.symbols.length ^ 2)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 +
          (45 * (M.states.length * M.symbols.length ^ 2)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 +
          18 * ((input.length + 1) ^ (k + 1)) ^ 3 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5) h6) h7) h8
      _ = (2 * (M.states.length + 2 * (M.states.length * M.states.length)) + 42 +
          6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) + 4 + 1 +
          54 * (M.states.length ^ 2 * M.symbols.length ^ 2) +
          45 * (M.states.length * M.symbols.length ^ 2) + 18) *
          ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
  obtain ⟨C0, hC0⟩ := encode_length_le_pow hT
  refine ⟨2 * (M.states.length + 2 * (M.states.length * M.states.length)) + 42 +
    6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) + 4 + 1 +
    54 * (M.states.length ^ 2 * M.symbols.length ^ 2) +
    45 * (M.states.length * M.symbols.length ^ 2) + 18 + C0, 3 * (k + 1), ?_⟩
  calc (encodeSym M input T).length
      = totalLiterals (encode M input T) + (encode M input T).length :=
        encodeSym_length_eq
    _ ≤ (2 * (M.states.length + 2 * (M.states.length * M.states.length)) + 42 +
        6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) + 4 + 1 +
        54 * (M.states.length ^ 2 * M.symbols.length ^ 2) +
        45 * (M.states.length * M.symbols.length ^ 2) + 18) *
          ((input.length + 1) ^ (k + 1)) ^ 3 + C0 * ((input.length + 1) ^ (k + 1)) ^ 3 :=
        Nat.add_le_add htot hC0
    _ = (2 * (M.states.length + 2 * (M.states.length * M.states.length)) + 42 +
        6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) + 4 + 1 +
        54 * (M.states.length ^ 2 * M.symbols.length ^ 2) +
        45 * (M.states.length * M.symbols.length ^ 2) + 18 + C0) *
          ((input.length + 1) ^ (k + 1)) ^ 3 := by ring
    _ = (2 * (M.states.length + 2 * (M.states.length * M.states.length)) + 42 +
        6 * (M.symbols.length + 2 * (M.symbols.length * M.symbols.length)) + 4 + 1 +
        54 * (M.states.length ^ 2 * M.symbols.length ^ 2) +
        45 * (M.states.length * M.symbols.length ^ 2) + 18 + C0) *
          (input.length + 1) ^ (3 * (k + 1)) := by
          congr 1
          rw [← Nat.pow_mul]
          congr 1
          ring

end PvsNP
