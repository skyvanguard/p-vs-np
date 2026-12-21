-- CookLevinWork: modelo de trabajo estructural para construir `encode`.
--
-- `CookLevinEfficiency` acota el *tamaño* de `encode`. Aquí se
-- define un coste de trabajo a partir de las operaciones de lista
-- que usan las definiciones de `CookLevinDefs`:
--   * una pasada sobre una lista (`List.map` / `List.filter`)
--     cuesta su longitud;
--   * `List.flatMap` cuesta la pasada sobre la lista exterior más
--     el trabajo interior de cada elemento;
--   * construir una cláusula cuesta su longitud (celdas).
-- El coste NO es una función abstracta postulada: está definido
-- recursivamente por esas operaciones, y sus cotas se deducen de
-- las mismas enumeraciones finitas (`List.range`, `filter`)
-- que dan las cotas de tamaño.
--
-- Alcance: se formaliza el trabajo de las tres familias basadas
-- en `exactlyOne` (estado, cabezal, símbolos). Las familias
-- `initial` / `accept` / `transition` / `frame` / `headContinuity`
-- y la simulación de este modelo por una máquina de Turing quedan
-- como trabajo siguiente (ver `notes/11-auditoria-modelos.md`).

import Mathlib.Tactic.Ring

import Formalization.SolutionCookLevin
import Formalization.CookLevinEfficiency

namespace PvsNP

/-- Coste de una pasada sobre una lista. -/
def scanCost {α : Type} (l : List α) : Nat := l.length

/-- Coste de un `flatMap`: pasada sobre la lista exterior más el
    trabajo interior de cada elemento. -/
def flatMapWork {α : Type} (f : α → Nat) (l : List α) : Nat :=
  (List.map f l).sum + l.length

theorem sum_map_le {α : Type} {f : α → Nat} {l : List α} {k : Nat}
    (h : ∀ x ∈ l, f x ≤ k) : (List.map f l).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : f x ≤ k := h x (by simp)
      have h2 : (List.map f xs).sum ≤ xs.length * k := ih (fun y hy => h y (by simp [hy]))
      calc f x + (List.map f xs).sum ≤ k + xs.length * k := Nat.add_le_add h1 h2
        _ = (xs.length + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega

theorem flatMapWork_le {α : Type} {f : α → Nat} {l : List α} {k : Nat}
    (h : ∀ x ∈ l, f x ≤ k) : flatMapWork f l ≤ l.length * (k + 1) := by
  unfold flatMapWork
  calc (List.map f l).sum + l.length ≤ l.length * k + l.length :=
        Nat.add_le_add (sum_map_le h) (Nat.le_refl _)
    _ = l.length * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]

/-- Trabajo de construir `exactlyOne vars`: la primera cláusula
    (una pasada, `vars.length` celdas) más el `flatMap` de pares:
    por cada `v₁`, escanear el filtro (longitud `m`) y construir
    `m` cláusulas de 2 literales, coste `3 * m`. -/
def exactlyOneWork (vars : List Nat) : Nat :=
  vars.length + flatMapWork (fun v₁ => 3 * (vars.filter (fun v₂ => v₂ > v₁)).length) vars

theorem exactlyOneWork_le (vars : List Nat) :
    exactlyOneWork vars ≤ 3 * vars.length ^ 2 + 2 * vars.length := by
  unfold exactlyOneWork
  calc vars.length + flatMapWork (fun v₁ => 3 * (vars.filter (fun v₂ => v₂ > v₁)).length) vars
      ≤ vars.length + vars.length * (3 * vars.length + 1) := by
        apply Nat.add_le_add_left
        apply flatMapWork_le
        intro x _
        have hfil := List.length_filter_le (fun v₂ => v₂ > x) vars
        omega
    _ ≤ 3 * vars.length ^ 2 + 2 * vars.length := by
        have hexp : vars.length * (3 * vars.length + 1) =
            3 * (vars.length ^ 2) + vars.length := by rw [Nat.pow_two]; ring
        omega

/-- Trabajo de la familia de estados: un `flatMap` sobre los
    tiempos, con un `exactlyOne` por tiempo. -/
def stateClausesWork (M : Machine) (T : Nat) : Nat :=
  flatMapWork (fun t => exactlyOneWork (M.states.map (stateVar M t))) (List.range (T + 1))

theorem stateClausesWork_le (M : Machine) (T : Nat) :
    stateClausesWork M T ≤ (T + 1) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) := by
  unfold stateClausesWork
  calc flatMapWork (fun t => exactlyOneWork (M.states.map (stateVar M t))) (List.range (T + 1))
      ≤ (List.range (T + 1)).length * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) := by
        apply flatMapWork_le
        intro t _
        have h := exactlyOneWork_le (vars := M.states.map (stateVar M t))
        rw [List.length_map] at h
        exact h
    _ = (T + 1) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) := by
        rw [List.length_range]

def headClausesWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  flatMapWork (fun t => exactlyOneWork ((List.range (Pmax input T)).map (headVar M input T t)))
    (List.range (T + 1))

theorem headClausesWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    headClausesWork M input T ≤
      (T + 1) * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) := by
  unfold headClausesWork
  calc flatMapWork (fun t => exactlyOneWork ((List.range (Pmax input T)).map (headVar M input T t)))
        (List.range (T + 1))
      ≤ (List.range (T + 1)).length * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) := by
        apply flatMapWork_le
        intro t _
        have h := exactlyOneWork_le (vars := (List.range (Pmax input T)).map (headVar M input T t))
        rw [List.length_map, List.length_range] at h
        exact h
    _ = (T + 1) * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) := by
        rw [List.length_range]

def symClausesWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  flatMapWork (fun t => flatMapWork (fun p => exactlyOneWork (M.symbols.map (symVar M input T t p)))
      (List.range (Pmax input T))) (List.range (T + 1))

theorem symClausesWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    symClausesWork M input T ≤
      (T + 1) * (Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) := by
  unfold symClausesWork
  calc flatMapWork (fun t => flatMapWork (fun p => exactlyOneWork (M.symbols.map (symVar M input T t p)))
        (List.range (Pmax input T))) (List.range (T + 1))
      ≤ (List.range (T + 1)).length * (Pmax input T *
          (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) := by
        apply flatMapWork_le
        intro t _
        calc flatMapWork (fun p => exactlyOneWork (M.symbols.map (symVar M input T t p)))
              (List.range (Pmax input T))
            ≤ (List.range (Pmax input T)).length *
                (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) := by
              apply flatMapWork_le
              intro p _
              have h := exactlyOneWork_le (vars := M.symbols.map (symVar M input T t p))
              rw [List.length_map] at h
              exact h
          _ = Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) := by
              rw [List.length_range]
    _ = (T + 1) * (Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) := by
        rw [List.length_range]

/-- Trabajo total de las tres familias basadas en `exactlyOne`. -/
def exactlyOneFamiliesWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  stateClausesWork M T + headClausesWork M input T + symClausesWork M input T

theorem exactlyOneFamiliesWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    exactlyOneFamiliesWork M input T ≤
      (T + 1) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) +
      (T + 1) * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) +
      (T + 1) * (Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) := by
  unfold exactlyOneFamiliesWork
  exact Nat.add_le_add (Nat.add_le_add (stateClausesWork_le M T) (headClausesWork_le M input T))
    (symClausesWork_le M input T)

/-- El trabajo de las tres familias de `exactlyOne` es polinómico
    en la longitud de la entrada cuando `T ≤ (n + 1) ^ k`, en la
    misma forma que `encode_length_le_pow`. -/
theorem exactlyOneFamiliesWork_le_pow {M : Machine} {input : List Symbol} {T : Nat}
    {k : Nat} (hT : T ≤ (input.length + 1) ^ k) :
    ∃ C, exactlyOneFamiliesWork M input T ≤ C * ((input.length + 1) ^ (k + 1)) ^ 3 := by
  have hBpos : 0 < (input.length + 1) ^ (k + 1) := Nat.pow_pos (by omega)
  have hB2 : 1 ≤ ((input.length + 1) ^ (k + 1)) ^ 2 :=
    Nat.one_le_pow 2 ((input.length + 1) ^ (k + 1)) hBpos
  have hnB : input.length + 1 ≤ (input.length + 1) ^ (k + 1) := by
    have h : (input.length + 1) ^ 1 ≤ (input.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h
  have hTB : T ≤ (input.length + 1) ^ (k + 1) :=
    Nat.le_trans hT (Nat.pow_le_pow_right (by omega) (by omega))
  have hT1 : T + 1 ≤ 2 * (input.length + 1) ^ (k + 1) := by omega
  have hP : Pmax input T ≤ 3 * (input.length + 1) ^ (k + 1) := by
    unfold Pmax; omega
  have hP2 : Pmax input T ^ 2 ≤ 9 * ((input.length + 1) ^ (k + 1)) ^ 2 := by
    calc Pmax input T ^ 2 ≤ (3 * (input.length + 1) ^ (k + 1)) ^ 2 :=
          Nat.pow_le_pow_left hP 2
      _ = 9 * ((input.length + 1) ^ (k + 1)) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; ring
  have hBleB2 : (input.length + 1) ^ (k + 1) ≤ ((input.length + 1) ^ (k + 1)) ^ 2 := by
    calc (input.length + 1) ^ (k + 1) = ((input.length + 1) ^ (k + 1)) ^ 1 :=
          (Nat.pow_one _).symm
      _ ≤ ((input.length + 1) ^ (k + 1)) ^ 2 := Nat.pow_le_pow_right hBpos (by omega)
  have h1 : (T + 1) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) ≤
      (2 * (3 * M.states.length ^ 2 + 2 * M.states.length + 1)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) ≤
          (2 * (input.length + 1) ^ (k + 1)) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) :=
          Nat.mul_le_mul hT1 (Nat.le_refl _)
      _ ≤ ((2 * (input.length + 1) ^ (k + 1)) *
            (3 * M.states.length ^ 2 + 2 * M.states.length + 1)) *
            ((input.length + 1) ^ (k + 1)) ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hBpos)
      _ = (2 * (3 * M.states.length ^ 2 + 2 * M.states.length + 1)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have h2 : (T + 1) * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) ≤
      68 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) ≤
          (2 * (input.length + 1) ^ (k + 1)) * (27 * ((input.length + 1) ^ (k + 1)) ^ 2 +
            6 * (input.length + 1) ^ (k + 1) + 1) := Nat.mul_le_mul hT1 (by omega)
      _ ≤ (2 * (input.length + 1) ^ (k + 1)) * (34 * ((input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 68 * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have h3 : (T + 1) * (Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) ≤
      (2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) ≤
          (2 * (input.length + 1) ^ (k + 1)) *
            ((3 * (input.length + 1) ^ (k + 1)) * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) :=
          Nat.mul_le_mul hT1 (by
            have hmul : Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) ≤
                (3 * (input.length + 1) ^ (k + 1)) * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) :=
              Nat.mul_le_mul_right _ hP
            omega)
      _ ≤ (2 * (input.length + 1) ^ (k + 1)) *
            (((input.length + 1) ^ (k + 1)) ^ 2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1)) :=
          Nat.mul_le_mul_left _ (by
            have h3b : (3 * (input.length + 1) ^ (k + 1)) * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) ≤
                ((input.length + 1) ^ (k + 1)) ^ 2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1)) := by
              calc (3 * (input.length + 1) ^ (k + 1)) * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) ≤
                    (3 * ((input.length + 1) ^ (k + 1)) ^ 2) * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hBleB2)
                _ = ((input.length + 1) ^ (k + 1)) ^ 2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1)) := by ring
            have hExpand : ((input.length + 1) ^ (k + 1)) ^ 2 *
                  (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) =
                ((input.length + 1) ^ (k + 1)) ^ 2 *
                  (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1)) +
                ((input.length + 1) ^ (k + 1)) ^ 2 := by
              rw [Nat.mul_add, Nat.mul_one]
            omega)
      _ = (2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  refine ⟨2 * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) + 68 +
      2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1), ?_⟩
  refine Nat.le_trans (exactlyOneFamiliesWork_le M input T) ?_
  have heq : (2 * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) + 68 +
        2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 =
      (2 * (3 * M.states.length ^ 2 + 2 * M.states.length + 1)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 +
      68 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (2 * (3 * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1)) *
        ((input.length + 1) ^ (k + 1)) ^ 3 := by
    rw [Nat.add_mul, Nat.add_mul]
  rw [heq]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

-- ---------------------------------------------------------------------
-- Las cinco familias restantes.  Mismo modelo: `filterMapWork` es el
-- trabajo de filtrar una lista y construir una cláusula de longitud
-- `c` por cada elemento que sobrevive (escaneo + celdas).

def filterMapWork {α : Type} (l : List α) (clauseLen : Nat) : Nat :=
  l.length * (clauseLen + 1)

theorem filterMapWork_le {α : Type} {l : List α} {l0 : List α}
    (hl : l.length ≤ l0.length) (c : Nat) :
    filterMapWork l c ≤ l0.length * (c + 1) :=
  Nat.mul_le_mul_right _ hl

theorem one_le_succ_mul {a b : Nat} : 1 ≤ (a + 1) * (b + 1) := by
  calc 1 = 1 * 1 := by simp
    _ ≤ (a + 1) * (b + 1) := Nat.mul_le_mul (by omega : 1 ≤ a + 1) (by omega : 1 ≤ b + 1)

/-- Si `1 ≤ X`, entonces `X * c + 1 ≤ (c + 1) * X`: absorbe el `+1`
    del coste exterior en el factor `c + 1`. -/
theorem mul_add_one_le {X c : Nat} (hX : 1 ≤ X) : X * c + 1 ≤ (c + 1) * X := by
  calc X * c + 1 = c * X + 1 := by rw [Nat.mul_comm X c]
    _ ≤ c * X + X := by omega
    _ = (c + 1) * X := by rw [Nat.add_mul, Nat.one_mul]

theorem flatMapWork_le_succ {α : Type} {f : α → Nat} {l : List α} {K : Nat}
    (h : ∀ x ∈ l, f x ≤ K) : flatMapWork f l ≤ (l.length + 1) * (K + 1) := by
  calc flatMapWork f l ≤ l.length * (K + 1) := flatMapWork_le h
    _ ≤ (l.length + 1) * (K + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)

def initialClausesWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  1 + 1 + flatMapWork (fun _ => 1) (List.range input.length) + (T + 1)

theorem initialClausesWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    initialClausesWork M input T ≤ 2 + 2 * input.length + (T + 1) := by
  unfold initialClausesWork
  have h : flatMapWork (fun _ => 1) (List.range input.length) ≤ 2 * input.length := by
    calc flatMapWork (fun _ => 1) (List.range input.length)
        ≤ (List.range input.length).length * (1 + 1) :=
          flatMapWork_le (fun _ _ => Nat.le_refl _)
      _ = 2 * input.length := by rw [List.length_range]; ring
  omega

def acceptClausesWork : Nat := 1

theorem acceptClausesWork_le : acceptClausesWork ≤ 1 := Nat.le_refl _

-- Transición: trabajo de construir las cláusulas prohibidas (sin
-- contar las comprobaciones `hasTransitionB`, que van aparte).
def transitionMainWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  flatMapWork (fun t => flatMapWork (fun q => flatMapWork (fun s =>
      flatMapWork (fun p => flatMapWork (fun q' => flatMapWork (fun s' =>
          filterMapWork ((List.range (Pmax input T)).filter
            (fun p' => !hasTransitionB M q s q' s' p p')) 6)
        (M.symbols)) (M.states)) (List.range (Pmax input T))) (M.symbols)) (M.states))
    (List.range T)

theorem transitionMainWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    transitionMainWork M input T ≤
      T * (M.states.length * (M.symbols.length * (Pmax input T * (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1) + 1) := by
  unfold transitionMainWork
  have e0 : ∀ (q s p q' s' : Nat), filterMapWork ((List.range (Pmax input T)).filter
        (fun p' => !hasTransitionB M q s q' s' p p')) 6 ≤ Pmax input T * 7 := by
    intro q s p q' s'
    unfold filterMapWork
    calc ((List.range (Pmax input T)).filter
          (fun p' => !hasTransitionB M q s q' s' p p')).length * (6 + 1)
        ≤ (List.range (Pmax input T)).length * (6 + 1) :=
          Nat.mul_le_mul_right _ (List.length_filter_le _ _)
      _ = Pmax input T * 7 := by rw [List.length_range]
  have e1 : ∀ (q s p q' : Nat), flatMapWork (fun s' => filterMapWork ((List.range (Pmax input T)).filter
        (fun p' => !hasTransitionB M q s q' s' p p')) 6) (M.symbols) ≤
      M.symbols.length * (Pmax input T * 7 + 1) := by
    intro q s p q'
    exact flatMapWork_le (fun s' _ => e0 q s p q' s')
  have e2 : ∀ (q s p : Nat), flatMapWork (fun q' => flatMapWork (fun s' => filterMapWork
        ((List.range (Pmax input T)).filter (fun p' => !hasTransitionB M q s q' s' p p')) 6)
        (M.symbols)) (M.states) ≤
      M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) := by
    intro q s p
    exact flatMapWork_le (fun q' _ => e1 q s p q')
  have e3 : ∀ (q s : Nat), flatMapWork (fun p => flatMapWork (fun q' => flatMapWork (fun s' =>
        filterMapWork ((List.range (Pmax input T)).filter
          (fun p' => !hasTransitionB M q s q' s' p p')) 6) (M.symbols)) (M.states))
        (List.range (Pmax input T)) ≤
      Pmax input T * (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) := by
    intro q s
    calc flatMapWork (fun p => flatMapWork (fun q' => flatMapWork (fun s' => filterMapWork
            ((List.range (Pmax input T)).filter (fun p' => !hasTransitionB M q s q' s' p p')) 6)
            (M.symbols)) (M.states)) (List.range (Pmax input T))
        ≤ (List.range (Pmax input T)).length *
            (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) :=
          flatMapWork_le (fun p _ => e2 q s p)
      _ = Pmax input T * (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) := by
          rw [List.length_range]
  have e4 : ∀ (q : Nat), flatMapWork (fun s => flatMapWork (fun p => flatMapWork (fun q' =>
        flatMapWork (fun s' => filterMapWork ((List.range (Pmax input T)).filter
          (fun p' => !hasTransitionB M q s q' s' p p')) 6) (M.symbols)) (M.states))
        (List.range (Pmax input T))) (M.symbols) ≤
      M.symbols.length * (Pmax input T *
        (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) := by
    intro q
    exact flatMapWork_le (fun s _ => e3 q s)
  have e5 : flatMapWork (fun q => flatMapWork (fun s => flatMapWork (fun p => flatMapWork (fun q' =>
        flatMapWork (fun s' => filterMapWork ((List.range (Pmax input T)).filter
          (fun p' => !hasTransitionB M q s q' s' p p')) 6) (M.symbols)) (M.states))
        (List.range (Pmax input T))) (M.symbols)) (M.states) ≤
      M.states.length * (M.symbols.length * (Pmax input T *
        (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1) :=
    flatMapWork_le (fun q _ => e4 q)
  calc flatMapWork (fun t => flatMapWork (fun q => flatMapWork (fun s => flatMapWork (fun p =>
          flatMapWork (fun q' => flatMapWork (fun s' => filterMapWork ((List.range (Pmax input T)).filter
            (fun p' => !hasTransitionB M q s q' s' p p')) 6) (M.symbols)) (M.states))
          (List.range (Pmax input T))) (M.symbols)) (M.states)) (List.range T)
      ≤ (List.range T).length * (M.states.length * (M.symbols.length * (Pmax input T * (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1) + 1) :=
        flatMapWork_le (l := List.range T) (fun t _ => e5)
    _ = T * (M.states.length * (M.symbols.length * (Pmax input T * (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1) + 1) := by
        rw [List.length_range]

/-- Trabajo de la familia de transición: cláusulas prohibidas más
    las comprobaciones `hasTransitionB`. Cada comprobación escanea
    `M.trans q s`, de longitud ≤ `Tm` (parámetro de la máquina fija;
    la validez no acota esa longitud, por eso se declara). -/
def transitionClausesWork (M : Machine) (input : List Symbol) (T : Nat) (Tm : Nat) : Nat :=
  transitionMainWork M input T +
    T * M.states.length * M.symbols.length * Pmax input T *
      M.states.length * M.symbols.length * Pmax input T * Tm

def frameClausesWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  flatMapWork (fun t => flatMapWork (fun q => flatMapWork (fun s => flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)) (6 * M.symbols.length)) (List.range (Pmax input T))) M.symbols) M.states) (List.range T)

theorem frameClausesWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    frameClausesWork M input T ≤
      T * (M.states.length * (M.symbols.length * (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1) := by
  unfold frameClausesWork
  have e0 : ∀ (p : Nat), filterMapWork ((List.range (Pmax input T)).filter (fun p' => p' ≠ p))
        (6 * M.symbols.length) ≤ Pmax input T * (6 * M.symbols.length + 1) := by
    intro p
    unfold filterMapWork
    calc ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).length * (6 * M.symbols.length + 1)
        ≤ (List.range (Pmax input T)).length * (6 * M.symbols.length + 1) :=
          Nat.mul_le_mul_right _ (List.length_filter_le _ _)
      _ = Pmax input T * (6 * M.symbols.length + 1) := by rw [List.length_range]
  have e1 : ∀ (q s : Nat), flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter
        (fun p' => p' ≠ p)) (6 * M.symbols.length)) (List.range (Pmax input T)) ≤
      Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) := by
    intro q s
    calc flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter
            (fun p' => p' ≠ p)) (6 * M.symbols.length)) (List.range (Pmax input T))
        ≤ (List.range (Pmax input T)).length * (Pmax input T * (6 * M.symbols.length + 1) + 1) :=
          flatMapWork_le (l := List.range (Pmax input T)) (fun p _ => e0 p)
      _ = Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) := by
          rw [List.length_range]
  have e2 : ∀ (q : Nat), flatMapWork (fun s => flatMapWork (fun p => filterMapWork
        ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)) (6 * M.symbols.length))
        (List.range (Pmax input T))) (M.symbols) ≤
      M.symbols.length * (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) := by
    intro q
    exact flatMapWork_le (fun s _ => e1 q s)
  have e3 : flatMapWork (fun q => flatMapWork (fun s => flatMapWork (fun p => filterMapWork
        ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)) (6 * M.symbols.length))
        (List.range (Pmax input T))) (M.symbols)) (M.states) ≤
      M.states.length * (M.symbols.length *
        (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1) :=
    flatMapWork_le (fun q _ => e2 q)
  calc flatMapWork (fun t => flatMapWork (fun q => flatMapWork (fun s => flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)) (6 * M.symbols.length)) (List.range (Pmax input T))) M.symbols) M.states) (List.range T)
      ≤ (List.range T).length * (M.states.length * (M.symbols.length * (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1) :=
        flatMapWork_le (l := List.range T) (fun t _ => e3)
    _ = T * (M.states.length * (M.symbols.length * (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1) := by
        rw [List.length_range]

def headContinuityClausesWork (M : Machine) (input : List Symbol) (T : Nat) : Nat :=
  flatMapWork (fun t => flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter
      (fun p' => p' < p - 1 ∨ p < p' - 1)) 2) (List.range (Pmax input T))) (List.range T)

theorem headContinuityClausesWork_le (M : Machine) (input : List Symbol) (T : Nat) :
    headContinuityClausesWork M input T ≤
      T * (Pmax input T * (Pmax input T * 3 + 1) + 1) := by
  unfold headContinuityClausesWork
  have e0 : ∀ (p : Nat), filterMapWork ((List.range (Pmax input T)).filter
        (fun p' => p' < p - 1 ∨ p < p' - 1)) 2 ≤ Pmax input T * 3 := by
    intro p
    unfold filterMapWork
    calc ((List.range (Pmax input T)).filter (fun p' => p' < p - 1 ∨ p < p' - 1)).length * (2 + 1)
        ≤ (List.range (Pmax input T)).length * (2 + 1) :=
          Nat.mul_le_mul_right _ (List.length_filter_le _ _)
      _ = Pmax input T * 3 := by rw [List.length_range]
  have e1 : flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter
        (fun p' => p' < p - 1 ∨ p < p' - 1)) 2) (List.range (Pmax input T)) ≤
      Pmax input T * (Pmax input T * 3 + 1) := by
    calc flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter
            (fun p' => p' < p - 1 ∨ p < p' - 1)) 2) (List.range (Pmax input T))
        ≤ (List.range (Pmax input T)).length * (Pmax input T * 3 + 1) := by
          apply flatMapWork_le
          intro p _
          exact e0 p
      _ = Pmax input T * (Pmax input T * 3 + 1) := by rw [List.length_range]
  calc flatMapWork (fun t => flatMapWork (fun p => filterMapWork ((List.range (Pmax input T)).filter
          (fun p' => p' < p - 1 ∨ p < p' - 1)) 2) (List.range (Pmax input T))) (List.range T)
      ≤ (List.range T).length * (Pmax input T * (Pmax input T * 3 + 1) + 1) := by
        apply flatMapWork_le
        intro t _
        exact e1
    _ = T * (Pmax input T * (Pmax input T * 3 + 1) + 1) := by rw [List.length_range]

/-- Trabajo total de construir `encode`, en el modelo de esta
    sección (familias de `exactlyOne` + las cinco restantes). -/
def encodeWork (M : Machine) (input : List Symbol) (T : Nat) (Tm : Nat) : Nat :=
  exactlyOneFamiliesWork M input T + initialClausesWork M input T + acceptClausesWork +
    transitionClausesWork M input T Tm + frameClausesWork M input T +
    headContinuityClausesWork M input T

theorem encodeWork_le (M : Machine) (input : List Symbol) (T : Nat) (Tm : Nat) :
    encodeWork M input T Tm ≤
      (T + 1) * (3 * M.states.length ^ 2 + 2 * M.states.length + 1) +
      (T + 1) * (3 * Pmax input T ^ 2 + 2 * Pmax input T + 1) +
      (T + 1) * (Pmax input T * (3 * M.symbols.length ^ 2 + 2 * M.symbols.length + 1) + 1) +
      (2 + 2 * input.length + (T + 1)) + 1 +
      (T * (M.states.length * (M.symbols.length * (Pmax input T * (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1) + 1)) +
        T * M.states.length * M.symbols.length * Pmax input T *
          M.states.length * M.symbols.length * Pmax input T * Tm +
      (T * (M.states.length * (M.symbols.length *
        (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1)) +
      (T * (Pmax input T * (Pmax input T * 3 + 1) + 1)) := by
  unfold encodeWork transitionClausesWork
  have h1 := exactlyOneFamiliesWork_le M input T
  have h2 := initialClausesWork_le M input T
  have h3 := acceptClausesWork_le
  have h4 := transitionMainWork_le M input T
  have h5 := frameClausesWork_le M input T
  have h6 := headContinuityClausesWork_le M input T
  omega

-- Cota polinómica del trabajo total.

theorem mul_add_one_le_succ {a X : Nat} (hX : 1 ≤ X) :
    a * X + 1 ≤ 2 * ((a + 1) * X) := by
  have h1 : a * X ≤ (a + 1) * X := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h2 : 1 ≤ (a + 1) * X := by
    calc 1 = 1 * 1 := by simp
      _ ≤ (a + 1) * X := Nat.mul_le_mul (by omega) hX
  calc a * X + 1 ≤ (a + 1) * X + (a + 1) * X := Nat.add_le_add h1 h2
    _ = 2 * ((a + 1) * X) := by ring

/-- Trabajo total de construir `encode` es polinómico en `n`
    cuando `T ≤ (n + 1) ^ k`, en el modelo de trabajo de esta
    sección. `Tm` acota la longitud de cada lista `M.trans q s`.
    La constante `C` depende de `M`, de `k` y de `Tm`. -/

theorem one_le_mul_pos {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  calc 1 = 1 * 1 := by simp
    _ ≤ a * b := Nat.mul_le_mul ha hb

theorem one_le_mul_of_pos {c X : Nat} (hc : 0 < c) (hX : 1 ≤ X) : 1 ≤ c * X :=
  Nat.le_trans hX (Nat.le_mul_of_pos_left X hc)

theorem mul_succ_add_one_le {a X : Nat} (hX : 1 ≤ X) :
    a * (X + 1) + 1 ≤ 2 * ((a + 1) * X) := by
  have hXpos : 0 < X := by omega
  have ha : a ≤ a * X := Nat.le_mul_of_pos_right a hXpos
  have h2 : 1 ≤ 2 * X := by omega
  calc a * (X + 1) + 1 = a * X + a + 1 := by ring
    _ ≤ a * X + (a * X) + (2 * X) := by omega
    _ = 2 * ((a + 1) * X) := by ring

theorem encodeWork_le_pow {M : Machine} {input : List Symbol} {T : Nat}
    {k : Nat} (hT : T ≤ (input.length + 1) ^ k) {Tm : Nat} :
    ∃ C, encodeWork M input T Tm ≤ C * ((input.length + 1) ^ (k + 1)) ^ 3 := by
  have hBpos : 0 < (input.length + 1) ^ (k + 1) := Nat.pow_pos (by omega)
  have hnB : input.length + 1 ≤ (input.length + 1) ^ (k + 1) := by
    have h : (input.length + 1) ^ 1 ≤ (input.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h
  have hTB : T ≤ (input.length + 1) ^ (k + 1) :=
    Nat.le_trans hT (Nat.pow_le_pow_right (by omega) (by omega))
  have hT1 : T + 1 ≤ 2 * (input.length + 1) ^ (k + 1) := by omega
  have hP : Pmax input T ≤ 3 * (input.length + 1) ^ (k + 1) := by
    unfold Pmax; omega
  have hP1 : Pmax input T + 1 ≤ 4 * (input.length + 1) ^ (k + 1) := by omega
  have hBle3 : (input.length + 1) ^ (k + 1) ≤ ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (input.length + 1) ^ (k + 1) = ((input.length + 1) ^ (k + 1)) ^ 1 :=
          (Nat.pow_one _).symm
      _ ≤ ((input.length + 1) ^ (k + 1)) ^ 3 := Nat.pow_le_pow_right hBpos (by omega)
  have hP1sq : 1 ≤ (Pmax input T + 1) ^ 2 := by
    rw [Nat.pow_two]
    calc 1 = 1 * 1 := by simp
      _ ≤ (Pmax input T + 1) * (Pmax input T + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hProd1 : 1 ≤ (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
      (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) := by
    calc 1 = 1 * 1 * 1 * 1 * 1 * 1 := by simp
      _ ≤ (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (by omega : (1 : Nat) ≤ M.states.length + 1)
            (by omega : (1 : Nat) ≤ M.symbols.length + 1))
          (by omega : (1 : Nat) ≤ Pmax input T + 1))
          (by omega : (1 : Nat) ≤ M.states.length + 1))
          (by omega : (1 : Nat) ≤ M.symbols.length + 1))
          (by omega : (1 : Nat) ≤ Pmax input T + 1)
  obtain ⟨Ce, hCe⟩ := exactlyOneFamiliesWork_le_pow hT
  have hInit : initialClausesWork M input T ≤ 4 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc initialClausesWork M input T ≤ 2 + 2 * input.length + (T + 1) :=
          initialClausesWork_le M input T
      _ ≤ 4 * (input.length + 1) ^ (k + 1) := by omega
      _ ≤ 4 * ((input.length + 1) ^ (k + 1)) ^ 3 := Nat.mul_le_mul_left 4 hBle3
  have hAcc : acceptClausesWork ≤ 1 * ((input.length + 1) ^ (k + 1)) ^ 3 :=
    Nat.le_mul_of_pos_right 1 (Nat.pow_pos hBpos)
  -- Transición principal: absorber los `+1` de cada nivel.
  have hTransMain : transitionMainWork M input T ≤
      1024 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
        (M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
        (M.symbols.length + 1) * (Pmax input T + 1)) := by
    have h0 : Pmax input T * 7 + 1 ≤ 8 * (Pmax input T + 1) := by omega
    have h1 : M.symbols.length * (8 * (Pmax input T + 1)) + 1 ≤
        16 * ((M.symbols.length + 1) * (Pmax input T + 1)) := by
      have hX : 1 ≤ 8 * (Pmax input T + 1) := by omega
      calc M.symbols.length * (8 * (Pmax input T + 1)) + 1
          ≤ 2 * ((M.symbols.length + 1) * (8 * (Pmax input T + 1))) :=
            mul_add_one_le_succ hX
        _ = 16 * ((M.symbols.length + 1) * (Pmax input T + 1)) := by ring
    have h2 : M.states.length * (16 * ((M.symbols.length + 1) * (Pmax input T + 1))) + 1 ≤
        32 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) := by
      have hX : 1 ≤ 16 * ((M.symbols.length + 1) * (Pmax input T + 1)) :=
        one_le_mul_of_pos (by omega) (one_le_mul_pos (by omega) (by omega))
      calc M.states.length * (16 * ((M.symbols.length + 1) * (Pmax input T + 1))) + 1
          ≤ 2 * ((M.states.length + 1) * (16 * ((M.symbols.length + 1) * (Pmax input T + 1)))) :=
            mul_add_one_le_succ hX
        _ = 32 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) := by ring
    have h3 : Pmax input T * (32 * ((M.states.length + 1) * (M.symbols.length + 1) *
          (Pmax input T + 1))) + 1 ≤
        64 * ((Pmax input T + 1) * (M.states.length + 1) * (M.symbols.length + 1) *
          (Pmax input T + 1)) := by
      have hX : 1 ≤ 32 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) :=
        one_le_mul_of_pos (by omega) (one_le_mul_pos (one_le_mul_pos (by omega) (by omega)) (by omega))
      calc Pmax input T * (32 * ((M.states.length + 1) * (M.symbols.length + 1) *
              (Pmax input T + 1))) + 1
          ≤ 2 * ((Pmax input T + 1) * (32 * ((M.states.length + 1) * (M.symbols.length + 1) *
              (Pmax input T + 1)))) := mul_add_one_le_succ hX
        _ = 64 * ((Pmax input T + 1) * (M.states.length + 1) * (M.symbols.length + 1) *
            (Pmax input T + 1)) := by ring
    have h4 : M.symbols.length * (64 * ((Pmax input T + 1) * (M.states.length + 1) *
          (M.symbols.length + 1) * (Pmax input T + 1))) + 1 ≤
        128 * ((M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
          (M.symbols.length + 1) * (Pmax input T + 1)) := by
      have hX : 1 ≤ 64 * ((Pmax input T + 1) * (M.states.length + 1) *
          (M.symbols.length + 1) * (Pmax input T + 1)) :=
        one_le_mul_of_pos (by omega) (one_le_mul_pos (one_le_mul_pos
          (one_le_mul_pos (by omega) (by omega)) (by omega)) (by omega))
      calc M.symbols.length * (64 * ((Pmax input T + 1) * (M.states.length + 1) *
              (M.symbols.length + 1) * (Pmax input T + 1))) + 1
          ≤ 2 * ((M.symbols.length + 1) * (64 * ((Pmax input T + 1) * (M.states.length + 1) *
              (M.symbols.length + 1) * (Pmax input T + 1)))) := mul_add_one_le_succ hX
        _ = 128 * ((M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
            (M.symbols.length + 1) * (Pmax input T + 1)) := by ring
    have h5 : M.states.length * (128 * ((M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1))) + 1 ≤
        256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) := by
      have hX : 1 ≤ 128 * ((M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) :=
        one_le_mul_of_pos (by omega) (one_le_mul_pos (one_le_mul_pos
          (one_le_mul_pos (one_le_mul_pos (by omega) (by omega)) (by omega)) (by omega))
          (by omega))
      calc M.states.length * (128 * ((M.symbols.length + 1) * (Pmax input T + 1) *
              (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1))) + 1
          ≤ 2 * ((M.states.length + 1) * (128 * ((M.symbols.length + 1) * (Pmax input T + 1) *
              (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)))) :=
            mul_add_one_le_succ hX
        _ = 256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
            (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) := by ring
    have hY : M.states.length * (M.symbols.length * (Pmax input T *
          (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1)
        ≤ 256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) := by
      calc M.states.length * (M.symbols.length * (Pmax input T *
              (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1)
          ≤ M.states.length * (M.symbols.length * (Pmax input T *
              (M.states.length * (M.symbols.length * (8 * (Pmax input T + 1)) + 1) + 1) + 1) + 1) := by
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            exact h0
        _ ≤ M.states.length * (M.symbols.length * (Pmax input T *
              (M.states.length * (16 * ((M.symbols.length + 1) * (Pmax input T + 1))) + 1) + 1) + 1) := by
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            exact h1
        _ ≤ M.states.length * (M.symbols.length * (Pmax input T *
              (32 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1))) + 1) + 1) := by
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            exact h2
        _ ≤ M.states.length * (M.symbols.length * (64 * ((Pmax input T + 1) * (M.states.length + 1) *
              (M.symbols.length + 1) * (Pmax input T + 1))) + 1) := by
            apply Nat.mul_le_mul_left
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            exact h3
        _ ≤ M.states.length * (128 * ((M.symbols.length + 1) * (Pmax input T + 1) *
              (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1))) := by
            apply Nat.mul_le_mul_left
            exact h4
        _ ≤ 256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
            (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) :=
          Nat.le_trans (Nat.le_succ _) h5
    calc transitionMainWork M input T ≤
          T * (M.states.length * (M.symbols.length * (Pmax input T *
            (M.states.length * (M.symbols.length * (Pmax input T * 7 + 1) + 1) + 1) + 1) + 1) + 1) :=
          transitionMainWork_le M input T
      _ ≤ T * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hY 1)
      _ ≤ 2 * ((T + 1) * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
          (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)))) := by
          have h256 : 1 ≤ 256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
              (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) :=
            one_le_mul_of_pos (by omega) hProd1
          have h1 : 256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
              (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) + 1
              ≤ 2 * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
                (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1))) := by omega
          calc T * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
                (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) + 1)
              ≤ (T + 1) * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
                  (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)) + 1) :=
                Nat.mul_le_mul_right _ (Nat.le_succ _)
            _ ≤ (T + 1) * (2 * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
                  (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)))) :=
                Nat.mul_le_mul_left _ h1
            _ = 2 * ((T + 1) * (256 * ((M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1) *
                  (M.states.length + 1) * (M.symbols.length + 1) * (Pmax input T + 1)))) := by ring
      _ ≤ 1024 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
          (M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
          (M.symbols.length + 1) * (Pmax input T + 1)) := by
          calc 2 * ((T + 1) * (256 * ((M.states.length + 1) * (M.symbols.length + 1) *
                (Pmax input T + 1) * (M.states.length + 1) * (M.symbols.length + 1) *
                (Pmax input T + 1))))
              ≤ 2 * ((2 * (input.length + 1) ^ (k + 1)) * (256 * ((M.states.length + 1) *
                  (M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
                  (M.symbols.length + 1) * (Pmax input T + 1)))) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hT1)
            _ = 1024 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
                (M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
                (M.symbols.length + 1) * (Pmax input T + 1)) := by ring
  have hTransCheck : T * M.states.length * M.symbols.length * Pmax input T *
          M.states.length * M.symbols.length * Pmax input T * Tm ≤
        (9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) *
          ((input.length + 1) ^ (k + 1)) ^ 3 := by
      calc T * M.states.length * M.symbols.length * Pmax input T *
            M.states.length * M.symbols.length * Pmax input T * Tm
          ≤ ((input.length + 1) ^ (k + 1) * M.states.length * M.symbols.length *
              (3 * (input.length + 1) ^ (k + 1)) * M.states.length * M.symbols.length *
              (3 * (input.length + 1) ^ (k + 1)) * Tm) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hTB (Nat.le_refl _)) (Nat.le_refl _)) hP)
              (Nat.le_refl _)) (Nat.le_refl _)) hP) (Nat.le_refl _)
        _ = (9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) *
              ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have hTrans : transitionClausesWork M input T Tm ≤
        (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16) +
          9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) *
          ((input.length + 1) ^ (k + 1)) ^ 3 := by
      unfold transitionClausesWork
      have hmain : transitionMainWork M input T ≤
          (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16)) *
            ((input.length + 1) ^ (k + 1)) ^ 3 := by
        calc transitionMainWork M input T ≤
              1024 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
                (M.symbols.length + 1) * (Pmax input T + 1) * (M.states.length + 1) *
                (M.symbols.length + 1) * (Pmax input T + 1)) := hTransMain
          _ ≤ 1024 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
                (M.symbols.length + 1) * (4 * (input.length + 1) ^ (k + 1)) * (M.states.length + 1) *
                (M.symbols.length + 1) * (4 * (input.length + 1) ^ (k + 1))) :=
              Nat.mul_le_mul_left 1024 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl ((input.length + 1) ^ (k + 1))) (Nat.le_refl (M.states.length + 1))) (Nat.le_refl (M.symbols.length + 1))) hP1) (Nat.le_refl (M.states.length + 1))) (Nat.le_refl (M.symbols.length + 1))) hP1)
          _ = (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16)) *
                ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
      calc transitionMainWork M input T + T * M.states.length * M.symbols.length * Pmax input T *
            M.states.length * M.symbols.length * Pmax input T * Tm
          ≤ (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16)) *
              ((input.length + 1) ^ (k + 1)) ^ 3 +
            (9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) *
              ((input.length + 1) ^ (k + 1)) ^ 3 := Nat.add_le_add hmain hTransCheck
        _ = (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16) +
              9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) *
              ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [Nat.add_mul]
  have hFrame : frameClausesWork M input T ≤
        (224 * (M.states.length + 1) * (M.symbols.length + 1) ^ 2 * 16) *
          ((input.length + 1) ^ (k + 1)) ^ 3 := by
      have f0 : Pmax input T * (6 * M.symbols.length + 1) ≤
          7 * ((Pmax input T + 1) * (M.symbols.length + 1)) := by
        have hexp : (Pmax input T + 1) * (M.symbols.length + 1) =
            Pmax input T * M.symbols.length + Pmax input T + M.symbols.length + 1 := by ring
        have hexp2 : Pmax input T * (6 * M.symbols.length + 1) =
            6 * (Pmax input T * M.symbols.length) + Pmax input T := by ring
        omega
      have f1 : Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1 ≤
          14 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1)) := by
        calc Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1
            ≤ Pmax input T * (7 * ((Pmax input T + 1) * (M.symbols.length + 1)) + 1) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left (Pmax input T) (Nat.add_le_add_right f0 1)) 1
          _ ≤ 2 * ((Pmax input T + 1) * (7 * ((Pmax input T + 1) * (M.symbols.length + 1)))) := by
            have hX : 1 ≤ 7 * ((Pmax input T + 1) * (M.symbols.length + 1)) :=
              one_le_mul_of_pos (by omega) (one_le_mul_pos (by omega) (by omega))
            exact mul_succ_add_one_le hX
          _ = 14 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1)) := by ring
      have f2 : M.symbols.length * (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1 ≤
          28 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2) := by
        calc M.symbols.length * (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1
            ≤ M.symbols.length * (14 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1))) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left M.symbols.length f1) 1
          _ ≤ 2 * ((M.symbols.length + 1) * (14 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1)))) := by
            have hX : 1 ≤ 14 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1)) :=
              one_le_mul_of_pos (by omega) ((one_le_mul_pos (Nat.one_le_pow 2 (Pmax input T + 1) (by omega)) (by omega)))
            exact mul_add_one_le_succ hX
          _ = 28 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2) := by ring
      have f3 : M.states.length * (M.symbols.length * (Pmax input T * (Pmax input T *
            (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1 ≤
          56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2) := by
        calc M.states.length * (M.symbols.length * (Pmax input T * (Pmax input T *
                (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1
            ≤ M.states.length * (28 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2)) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left M.states.length f2) 1
          _ ≤ 2 * ((M.states.length + 1) * (28 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2))) := by
            have hX : 1 ≤ 28 * ((Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2) :=
              one_le_mul_of_pos (by omega) (one_le_mul_pos (Nat.one_le_pow 2 (Pmax input T + 1) (by omega)) (Nat.one_le_pow 2 (M.symbols.length + 1) (by omega)))
            exact mul_add_one_le_succ hX
          _ = 56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2) := by ring
      calc frameClausesWork M input T ≤
            T * (M.states.length * (M.symbols.length *
              (Pmax input T * (Pmax input T * (6 * M.symbols.length + 1) + 1) + 1) + 1) + 1) :=
            frameClausesWork_le M input T
        _ ≤ T * (56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2)) :=
            Nat.mul_le_mul_left _ f3
        _ ≤ T * (56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2)) + 1 :=
            Nat.le_succ _
        _ ≤ 2 * ((T + 1) * (56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 *
              (M.symbols.length + 1) ^ 2))) := by
            have hX : 1 ≤ 56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 * (M.symbols.length + 1) ^ 2) :=
              one_le_mul_of_pos (by omega) (one_le_mul_pos (one_le_mul_pos (by omega)
                (Nat.one_le_pow 2 (Pmax input T + 1) (by omega)))
                (Nat.one_le_pow 2 (M.symbols.length + 1) (by omega)))
            exact mul_add_one_le_succ hX
        _ ≤ 224 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
              ((4 * (input.length + 1) ^ (k + 1)) ^ 2) * (M.symbols.length + 1) ^ 2) := by
            calc 2 * ((T + 1) * (56 * ((M.states.length + 1) * (Pmax input T + 1) ^ 2 *
                    (M.symbols.length + 1) ^ 2)))
                ≤ 2 * ((2 * (input.length + 1) ^ (k + 1)) * (56 * ((M.states.length + 1) *
                    ((4 * (input.length + 1) ^ (k + 1)) ^ 2) * (M.symbols.length + 1) ^ 2))) :=
                  Nat.mul_le_mul_left 2 (Nat.mul_le_mul hT1 (Nat.mul_le_mul_left 56
                    (Nat.mul_le_mul_right ((M.symbols.length + 1) ^ 2) (Nat.mul_le_mul_left (M.states.length + 1) (Nat.pow_le_pow_left hP1 2)))))
              _ = 224 * ((input.length + 1) ^ (k + 1) * (M.states.length + 1) *
                  ((4 * (input.length + 1) ^ (k + 1)) ^ 2) * (M.symbols.length + 1) ^ 2) := by ring
        _ = (224 * (M.states.length + 1) * (M.symbols.length + 1) ^ 2 * 16) *
              ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have hHead : headContinuityClausesWork M input T ≤
        512 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
      have c0 : Pmax input T * 3 + 1 ≤ 4 * (Pmax input T + 1) := by omega
      have c1 : Pmax input T * (Pmax input T * 3 + 1) + 1 ≤ 8 * ((Pmax input T + 1) ^ 2) := by
        calc Pmax input T * (Pmax input T * 3 + 1) + 1
            ≤ Pmax input T * (4 * (Pmax input T + 1)) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left (Pmax input T) c0) 1
          _ ≤ 2 * ((Pmax input T + 1) * (4 * (Pmax input T + 1))) := mul_add_one_le_succ (by omega)
          _ = 8 * ((Pmax input T + 1) ^ 2) := by ring
      calc headContinuityClausesWork M input T ≤
            T * (Pmax input T * (Pmax input T * 3 + 1) + 1) :=
            headContinuityClausesWork_le M input T
        _ ≤ T * (8 * ((Pmax input T + 1) ^ 2)) := Nat.mul_le_mul_left _ c1
        _ ≤ T * (8 * ((Pmax input T + 1) ^ 2)) + 1 := Nat.le_succ _
        _ ≤ 2 * ((T + 1) * (8 * ((Pmax input T + 1) ^ 2))) := by
            have hX : 1 ≤ 8 * ((Pmax input T + 1) ^ 2) :=
              one_le_mul_of_pos (by omega) (Nat.one_le_pow 2 (Pmax input T + 1) (by omega))
            exact mul_add_one_le_succ hX
        _ ≤ 32 * ((input.length + 1) ^ (k + 1) * ((Pmax input T + 1) ^ 2)) := by
            calc 2 * ((T + 1) * (8 * ((Pmax input T + 1) ^ 2)))
                ≤ 2 * ((2 * (input.length + 1) ^ (k + 1)) * (8 * ((Pmax input T + 1) ^ 2))) :=
                  by apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; exact hT1
              _ = 32 * ((input.length + 1) ^ (k + 1) * ((Pmax input T + 1) ^ 2)) := by ring
        _ ≤ 32 * ((input.length + 1) ^ (k + 1) * ((4 * (input.length + 1) ^ (k + 1)) ^ 2)) :=
            Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left ((input.length + 1) ^ (k + 1)) (Nat.pow_le_pow_left hP1 2))
        _ = 512 * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  refine ⟨Ce + 4 + 1 + (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16) +
        9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) +
      (224 * (M.states.length + 1) * (M.symbols.length + 1) ^ 2 * 16) + 512, ?_⟩
  have heq : (Ce + 4 + 1 + (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16) +
          9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) +
        (224 * (M.states.length + 1) * (M.symbols.length + 1) ^ 2 * 16) + 512) *
          ((input.length + 1) ^ (k + 1)) ^ 3 =
        Ce * ((input.length + 1) ^ (k + 1)) ^ 3 +
        4 * ((input.length + 1) ^ (k + 1)) ^ 3 +
        1 * ((input.length + 1) ^ (k + 1)) ^ 3 +
        (1024 * ((M.states.length + 1) ^ 2 * (M.symbols.length + 1) ^ 2 * 16) +
          9 * Tm * M.states.length ^ 2 * M.symbols.length ^ 2) *
          ((input.length + 1) ^ (k + 1)) ^ 3 +
        (224 * (M.states.length + 1) * (M.symbols.length + 1) ^ 2 * 16) *
          ((input.length + 1) ^ (k + 1)) ^ 3 +
        512 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [heq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hCe hInit) hAcc) hTrans) hFrame) hHead

end PvsNP
