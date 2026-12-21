-- CookLevinEfficiency: cota polinómica única para `encode`.
--
-- `SolutionCookLevin.encode_length_le` acota la longitud de
-- `encode M input T` por una suma de ocho términos, polinómica en
-- `T`, `Pmax input T` y los tamaños fijos de `M`. Aquí se colapsa
-- esa suma, bajo la hipótesis que ya usa `NP_Language`
-- (`T ≤ (n + 1) ^ k` con `n = input.length`), a la forma estándar
-- `C * ((n + 1) ^ (k + 1)) ^ 3`, y de ahí a `∃ C K, ≤ C * (n + 1) ^ K`.
--
-- Qué NO prueba esto: que construir `encode` tome tiempo
-- polinómico en una máquina de Turing. Solo acota el tamaño de la
-- salida. La computabilidad de `encode` es por construcción
-- (operaciones de listas y `hasTransitionB` decidible), pero un
-- modelo de coste para esas operaciones queda como trabajo futuro
-- (ver `notes/11-auditoria-modelos.md` §3). Sin Mathlib.

import Mathlib.Tactic.Ring

import Formalization.SolutionCookLevin
import Formalization.SoundCookLevinDefs

namespace PvsNP

theorem pow_three_eq {B : Nat} : B ^ 3 = B ^ 2 * B := Nat.pow_succ B 2

/-- Con `T ≤ (n + 1) ^ k`, la longitud de `encode M input T` es ≤
    `C * ((n + 1) ^ (k + 1)) ^ 3`, con `C` explícita en los tamaños
    de la máquina. `(input.length + 1) ^ (k + 1) = (n + 1) ^ (k + 1)` domina a `n`, a `T` y,
    salvo un factor 3, a `Pmax input T = n + T + 1`. -/
theorem encode_length_le_pow {M : Machine} {input : List Symbol} {T : Nat}
    {k : Nat} (hT : T ≤ (input.length + 1) ^ k) :
    ∃ C, (encode M input T).length ≤ C * ((input.length + 1) ^ (k + 1)) ^ 3 := by
  have hBpos : 0 < (input.length + 1) ^ (k + 1) := Nat.pow_pos (by omega)
  have hB1 : 1 ≤ (input.length + 1) ^ (k + 1) := hBpos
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
    calc Pmax input T ^ 2 ≤ (3 * (input.length + 1) ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hP 2
      _ = 9 * ((input.length + 1) ^ (k + 1)) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; ring
  have h1 : (T + 1) * (1 + M.states.length ^ 2) ≤
      (2 * (1 + M.states.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (1 + M.states.length ^ 2) ≤ (2 * (input.length + 1) ^ (k + 1)) * (1 + M.states.length ^ 2) :=
          Nat.mul_le_mul hT1 (Nat.le_refl _)
      _ ≤ ((2 * (input.length + 1) ^ (k + 1)) * (1 + M.states.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 2 :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos hBpos)
      _ = (2 * (1 + M.states.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have h2 : (T + 1) * (1 + Pmax input T ^ 2) ≤ 20 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * (1 + Pmax input T ^ 2) ≤ (2 * (input.length + 1) ^ (k + 1)) * (1 + 9 * ((input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul hT1 (by omega)
      _ ≤ (2 * (input.length + 1) ^ (k + 1)) * (10 * ((input.length + 1) ^ (k + 1)) ^ 2) := Nat.mul_le_mul_left (2 * (input.length + 1) ^ (k + 1)) (by omega)
      _ = 20 * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have h3 : (T + 1) * Pmax input T * (1 + M.symbols.length ^ 2) ≤
      (6 * (1 + M.symbols.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc (T + 1) * Pmax input T * (1 + M.symbols.length ^ 2) ≤
          ((2 * (input.length + 1) ^ (k + 1)) * (3 * (input.length + 1) ^ (k + 1))) * (1 + M.symbols.length ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hT1 hP) (Nat.le_refl _)
      _ ≤ (((2 * (input.length + 1) ^ (k + 1)) * (3 * (input.length + 1) ^ (k + 1))) * (1 + M.symbols.length ^ 2)) * (input.length + 1) ^ (k + 1) :=
          Nat.le_mul_of_pos_right _ hBpos
      _ = (6 * (1 + M.symbols.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have h4 : 2 + input.length + (T + 1) ≤ 4 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc 2 + input.length + (T + 1) ≤ 4 * (input.length + 1) ^ (k + 1) := by omega
      _ ≤ (4 * (input.length + 1) ^ (k + 1)) * ((input.length + 1) ^ (k + 1)) ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hBpos)
      _ = 4 * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  have h5 : 1 ≤ 1 * ((input.length + 1) ^ (k + 1)) ^ 3 := Nat.le_mul_of_pos_right 1 (Nat.pow_pos hBpos)
  have h6 : T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2 ≤
      (9 * M.states.length ^ 2 * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2 ≤
          ((input.length + 1) ^ (k + 1) * M.states.length ^ 2 * M.symbols.length ^ 2) * (9 * ((input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hTB (Nat.le_refl _)) (Nat.le_refl _)) hP2
      _ = (9 * M.states.length ^ 2 * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 := by
          rw [pow_three_eq]; ring
  have h7 : T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2 ≤
      (9 * M.states.length * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2 ≤
          ((input.length + 1) ^ (k + 1) * M.states.length * M.symbols.length ^ 2) * (9 * ((input.length + 1) ^ (k + 1)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hTB (Nat.le_refl _)) (Nat.le_refl _)) hP2
      _ = (9 * M.states.length * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 := by
          rw [pow_three_eq]; ring
  have h8 : T * Pmax input T ^ 2 ≤ 9 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    calc T * Pmax input T ^ 2 ≤ (input.length + 1) ^ (k + 1) * (9 * ((input.length + 1) ^ (k + 1)) ^ 2) := Nat.mul_le_mul hTB hP2
      _ = 9 * ((input.length + 1) ^ (k + 1)) ^ 3 := by rw [pow_three_eq]; ring
  refine ⟨2 * (1 + M.states.length ^ 2) + 20 + 6 * (1 + M.symbols.length ^ 2) +
      4 + 1 + 9 * M.states.length ^ 2 * M.symbols.length ^ 2 +
      9 * M.states.length * M.symbols.length ^ 2 + 9, ?_⟩
  apply Nat.le_trans encode_length_le
  have hsum : (T + 1) * (1 + M.states.length ^ 2) +
        (T + 1) * (1 + Pmax input T ^ 2) +
        (T + 1) * Pmax input T * (1 + M.symbols.length ^ 2) +
        (2 + input.length + (T + 1)) + 1 +
        T * M.states.length ^ 2 * M.symbols.length ^ 2 * Pmax input T ^ 2 +
        T * M.states.length * M.symbols.length ^ 2 * Pmax input T ^ 2 +
        T * Pmax input T ^ 2 ≤
      (2 * (1 + M.states.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      20 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (6 * (1 + M.symbols.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      4 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      1 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (9 * M.states.length ^ 2 * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (9 * M.states.length * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      9 * ((input.length + 1) ^ (k + 1)) ^ 3 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5) h6) h7) h8
  have heq : (2 * (1 + M.states.length ^ 2) + 20 + 6 * (1 + M.symbols.length ^ 2) +
        4 + 1 + 9 * M.states.length ^ 2 * M.symbols.length ^ 2 +
        9 * M.states.length * M.symbols.length ^ 2 + 9) *
        ((input.length + 1) ^ (k + 1)) ^ 3 =
      (2 * (1 + M.states.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      20 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (6 * (1 + M.symbols.length ^ 2)) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      4 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      1 * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (9 * M.states.length ^ 2 * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      (9 * M.states.length * M.symbols.length ^ 2) * ((input.length + 1) ^ (k + 1)) ^ 3 +
      9 * ((input.length + 1) ^ (k + 1)) ^ 3 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [heq]
  exact hsum

/-- Forma estándar: existe `C` y `K` (dependientes de `M` y de `k`)
    con `(encode M input T).length ≤ C * (input.length + 1) ^ K`. -/
theorem encode_length_le_poly {M : Machine} {input : List Symbol} {T : Nat}
    {k : Nat} (hT : T ≤ (input.length + 1) ^ k) :
    ∃ C K, (encode M input T).length ≤ C * (input.length + 1) ^ K := by
  obtain ⟨C, hC⟩ := encode_length_le_pow hT
  exact ⟨C, (k + 1) * 3, by rw [Nat.pow_mul]; exact hC⟩

/-- Corolario para `NP_Language`: la codificación de la traza de un
    lenguaje en NP (modelo de máquinas) tiene tamaño polinómico en
    la longitud de la entrada, con constantes dependientes del
    lenguaje (a través de `M` y `k`). -/
theorem encode_length_le_poly_of_NP_Language {L : List Symbol → Prop}
    (hL : NP_Language L) {input : List Symbol} :
    ∃ (M : Machine) (Tbound : Nat → Nat) (C K : Nat),
      M.Valid ∧ (∃ k, ∀ n, Tbound n ≤ (n + 1) ^ k) ∧
        (encode M input (Tbound input.length)).length ≤ C * (input.length + 1) ^ K := by
  obtain ⟨M, Tbound, hM, hk, _hacc⟩ := hL
  obtain ⟨k, hk⟩ := hk
  obtain ⟨C, hC⟩ := encode_length_le_pow (M := M) (input := input)
    (T := Tbound input.length) (k := k) (hk input.length)
  exact ⟨M, Tbound, C, (k + 1) * 3, hM, ⟨k, hk⟩, by rw [Nat.pow_mul]; exact hC⟩

end PvsNP
