-- CookLevinDecrementFrom: decremento de un bloque unario desde un
-- cabezal arbitrario h0 >= 1, con el prefijo de la cinta intacto.
-- Prerrequisito del bucle: la prueba del contador debe poder
-- partir desde el separador entre la zona de trabajo y el
-- contador, no solo desde el origen. A diferencia de
-- decrementReturnMachine, el retorno al origen no puede apoyarse
-- en el clamping de Nat en 0: tras desmarcar, una fase de retorno
-- lleva el cabezal de h0 - 1 a h0 y una fase final acepta. En
-- 2 * k + 3 pasos decrementa el bloque que empieza en h0.

import Formalization.CookLevinDecrement

namespace PvsNP

/-- Leer en una concatenacion desplazada por la longitud del prefijo. -/
theorem tapeAt_append_offset {a b : List Symbol} {p : Nat} :
    tapeAt (a ++ b) (a.length + p) = tapeAt b p := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [show xs.length + 1 + p = (xs.length + p) + 1 from by omega]
    exact ih

/-- Leer justo despues de un prefijo de copias. -/
theorem tapeAt_replicate_head {h0 : Nat} {rest : List Symbol} :
    tapeAt (List.replicate h0 1 ++ rest) h0 = tapeAt rest 0 := by
  induction h0 with
  | zero => simp
  | succ h0 ih => exact ih

/-- Escribir justo despues de un prefijo de copias. -/
theorem updateTape_replicate_head {h0 : Nat} {rest : List Symbol} {s : Nat} :
    updateTape (List.replicate h0 1 ++ rest) h0 s =
      List.replicate h0 1 ++ updateTape rest 0 s := by
  induction h0 with
  | zero => simp
  | succ h0 ih =>
    rw [List.replicate_succ,
      show (1 :: List.replicate h0 1) ++ rest = [1] ++ (List.replicate h0 1 ++ rest) from rfl,
      show h0 + 1 = ([1] : List Symbol).length + h0 from by simp only [List.length_singleton]; omega,
      updateTape_append, ih]
    rfl

/-- Decrementar un bloque unario desde h0 >= 1 y volver a h0. -/
def decrementFromMachine (L : Nat) : Machine where
  states := List.range 5
  symbols := List.range L
  start := 0
  accept := 4
  trans := fun q s => match q with
    | 0 => if s = 1 then [(0, 2, .Right)] else if s = 0 then [(1, 0, .Left)] else []
    | 1 => if s = 2 then [(2, 0, .Left)] else []
    | 2 => if s = 2 then [(2, 1, .Left)] else if s = 1 then [(3, 1, .Right)] else []
    | 3 => if s = 1 then [(4, 1, .Stay)] else if s = 0 then [(4, 0, .Stay)] else []
    | 4 => if s = 1 then [(4, 1, .Stay)] else if s = 0 then [(4, 0, .Stay)] else []
    | _ => []

theorem decrementFromMachine_valid {L : Nat} (hL : 3 ≤ L) :
    (decrementFromMachine L).Valid := by
  refine ⟨by simp [decrementFromMachine], by simp [decrementFromMachine],
    List.mem_range.mpr (by omega), by simp [decrementFromMachine],
    by simp [decrementFromMachine], ?_⟩
  intro q s _ _ tr htr
  unfold decrementFromMachine at htr
  cases q with
  | zero =>
    by_cases h1 : s = 1
    · simp [h1] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [decrementFromMachine], by show 2 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
    · by_cases h0 : s = 0
      · simp [h1, h0] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [decrementFromMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · simp [h1, h0] at htr
  | succ q =>
    cases q with
    | zero =>
      by_cases h2 : s = 2
      · simp [h2] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [decrementFromMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · simp [h2] at htr
    | succ q =>
      cases q with
      | zero =>
        by_cases h2 : s = 2
        · simp [h2] at htr
          rcases htr with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [decrementFromMachine], by show (1 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
        · by_cases h1 : s = 1
          · simp [h2, h1] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [decrementFromMachine], by show (1 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
          · simp [h2, h1] at htr
      | succ q =>
        cases q with
        | zero =>
          by_cases h1 : s = 1
          · simp [h1] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [decrementFromMachine], by show (1 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
          · by_cases h0 : s = 0
            · simp [h1, h0] at htr
              rcases htr with ⟨rfl, rfl, rfl⟩
              exact ⟨by simp [decrementFromMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
            · simp [h1, h0] at htr
        | succ q =>
          cases q with
          | zero =>
            by_cases h1 : s = 1
            · simp [h1] at htr
              rcases htr with ⟨rfl, rfl, rfl⟩
              exact ⟨by simp [decrementFromMachine], by show (1 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
            · by_cases h0 : s = 0
              · simp [h1, h0] at htr
                rcases htr with ⟨rfl, rfl, rfl⟩
                exact ⟨by simp [decrementFromMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
              · simp [h1, h0] at htr
          | succ _ => simp at htr

theorem decrementFromMachine_deterministic (L : Nat) :
    Deterministic (decrementFromMachine L) := by
  intro q s
  unfold decrementFromMachine
  cases q with
  | zero =>
    by_cases h1 : s = 1
    · simp [h1]
    · by_cases h0 : s = 0
      · simp [h1, h0]
      · simp [h1, h0]
  | succ q =>
    cases q with
    | zero =>
      by_cases h2 : s = 2
      · simp [h2]
      · simp [h2]
    | succ q =>
      cases q with
      | zero =>
        by_cases h2 : s = 2
        · simp [h2]
        · by_cases h1 : s = 1
          · simp [h2, h1]
          · simp [h2, h1]
      | succ q =>
        cases q with
        | zero =>
          by_cases h1 : s = 1
          · simp [h1]
          · by_cases h0 : s = 0
            · simp [h1, h0]
            · simp [h1, h0]
        | succ q =>
          cases q with
          | zero =>
            by_cases h1 : s = 1
            · simp [h1]
            · by_cases h0 : s = 0
              · simp [h1, h0]
              · simp [h1, h0]
          | succ _ => simp

/-- Traza explicita de decrementFromMachine sobre
    `List.replicate n 1` partiendo del cabezal h0 (1 <= h0 < n):
    decrementa el bloque de unos que empieza en h0 y retorna el
    cabezal a h0 en 2 * (n - h0) + 3 pasos. -/
def decrementFromTrace (n h0 t : Nat) : Config :=
  if t ≤ n - h0 then
    (0, h0 + t, List.replicate h0 1 ++ List.replicate t 2 ++ List.replicate (n - h0 - t) 1)
  else if t = (n - h0) + 1 then
    (1, h0 + (n - h0) - 1, List.replicate h0 1 ++ List.replicate (n - h0) 2 ++ [0])
  else if t ≤ 2 * (n - h0) + 1 then
    (2, (h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1,
      List.replicate h0 1 ++ List.replicate ((n - h0) - (t - ((n - h0) + 1))) 2 ++
        List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0])
  else if t = 2 * (n - h0) + 2 then
    (3, h0, List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0])
  else (4, h0, List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0])

theorem decrementFromTrace_eq_of_le {n h0 t : Nat} (h : t ≤ n - h0) :
    decrementFromTrace n h0 t =
      (0, h0 + t, List.replicate h0 1 ++ List.replicate t 2 ++ List.replicate (n - h0 - t) 1) := by
  simp [decrementFromTrace, h]

theorem decrementFromTrace_eq_of_succ {n h0 t : Nat} (h : t = (n - h0) + 1) :
    decrementFromTrace n h0 t =
      (1, h0 + (n - h0) - 1, List.replicate h0 1 ++ List.replicate (n - h0) 2 ++ [0]) := by
  rw [decrementFromTrace, if_neg (by omega : ¬ (t ≤ n - h0)), if_pos h]

theorem decrementFromTrace_eq_of_mid {n h0 t : Nat}
    (h1 : (n - h0) + 1 < t) (h2 : t ≤ 2 * (n - h0) + 1) :
    decrementFromTrace n h0 t =
      (2, (h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1,
        List.replicate h0 1 ++ List.replicate ((n - h0) - (t - ((n - h0) + 1))) 2 ++
          List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0]) := by
  rw [decrementFromTrace, if_neg (by omega : ¬ (t ≤ n - h0)),
    if_neg (by omega : ¬ t = (n - h0) + 1), if_pos h2]

theorem decrementFromTrace_eq_of_return {n h0 t : Nat} (h : t = 2 * (n - h0) + 2) :
    decrementFromTrace n h0 t =
      (3, h0, List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) := by
  rw [decrementFromTrace, if_neg (by omega : ¬ (t ≤ n - h0)),
    if_neg (by omega : ¬ t = (n - h0) + 1),
    if_neg (by omega : ¬ t ≤ 2 * (n - h0) + 1), if_pos h]

theorem decrementFromTrace_eq_of_gt {n h0 t : Nat} (h : 2 * (n - h0) + 2 < t) :
    decrementFromTrace n h0 t =
      (4, h0, List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) := by
  rw [decrementFromTrace, if_neg (by omega : ¬ (t ≤ n - h0)),
    if_neg (by omega : ¬ t = (n - h0) + 1),
    if_neg (by omega : ¬ t ≤ 2 * (n - h0) + 1),
    if_neg (by omega : ¬ t = 2 * (n - h0) + 2)]


theorem decrementFrom_step_mark {n h0 t : Nat} (h : t < n - h0) :
    Step (decrementFromMachine 3) (decrementFromTrace n h0 t)
      (decrementFromTrace n h0 (t + 1)) := by
  rw [decrementFromTrace_eq_of_le (Nat.le_of_lt h),
    decrementFromTrace_eq_of_le (by omega)]
  have hread : tapeAt (List.replicate h0 1 ++ List.replicate t 2 ++
        List.replicate (n - h0 - t) 1) (h0 + t) = 1 := by
    simp only [List.append_assoc]
    rw [show h0 + t = (List.replicate h0 1).length + t from by rw [List.length_replicate],
      tapeAt_append_offset, tapeAt_replicate_append, tapeAt_replicate_zero]
    rw [if_neg (by omega : n - h0 - t ≠ 0)]
  refine ⟨0, 2, .Right, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 0
        (tapeAt (List.replicate h0 1 ++ List.replicate t 2 ++
          List.replicate (n - h0 - t) 1) (h0 + t)) =
        [(0, 2, Move.Right)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show h0 + (t + 1) = (h0 + t) + 1
    omega
  · show List.replicate h0 1 ++ List.replicate (t + 1) 2 ++
        List.replicate (n - h0 - (t + 1)) 1 =
        updateTape (List.replicate h0 1 ++ List.replicate t 2 ++
          List.replicate (n - h0 - t) 1) (h0 + t) 2
    simp only [List.append_assoc]
    rw [show h0 + t = (List.replicate h0 1).length + t from by rw [List.length_replicate],
      updateTape_append, updateTape_replicate_mark (Nat.le_of_lt h)]

theorem decrementFrom_step_mark_end {n h0 : Nat} (h0n : h0 < n) :
    Step (decrementFromMachine 3) (decrementFromTrace n h0 (n - h0))
      (decrementFromTrace n h0 ((n - h0) + 1)) := by
  rw [decrementFromTrace_eq_of_le (Nat.le_refl _),
    decrementFromTrace_eq_of_succ rfl]
  have hread : tapeAt (List.replicate h0 1 ++ List.replicate (n - h0) 2 ++
        List.replicate (n - h0 - (n - h0)) 1) (h0 + (n - h0)) = 0 := by
    simp only [List.append_assoc]
    rw [show h0 + (n - h0) = (List.replicate h0 1).length + (n - h0)
          from by rw [List.length_replicate],
      tapeAt_append_offset, tapeAt_replicate_append, tapeAt_replicate_zero]
    simp
  refine ⟨1, 0, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 0
        (tapeAt (List.replicate h0 1 ++ List.replicate (n - h0) 2 ++
          List.replicate (n - h0 - (n - h0)) 1) (h0 + (n - h0))) =
        [(1, 0, Move.Left)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · rfl
  · show List.replicate h0 1 ++ List.replicate (n - h0) 2 ++ [0] =
        updateTape (List.replicate h0 1 ++ List.replicate (n - h0) 2 ++
          List.replicate (n - h0 - (n - h0)) 1) (h0 + (n - h0)) 0
    simp only [List.append_assoc]
    rw [show h0 + (n - h0) = (List.replicate h0 1).length + (n - h0)
          from by rw [List.length_replicate],
      updateTape_append]
    have htape : updateTape (List.replicate (n - h0) 2 ++
          List.replicate (n - h0 - (n - h0)) 1) (n - h0) 0 =
        List.replicate (n - h0) 2 ++ [0] := by
      cases n - h0 with
      | zero => rfl
      | succ k =>
        rw [Nat.sub_self, List.replicate_zero, List.append_nil,
          updateTape_replicate_succ_length]
    rw [htape]

theorem decrementFrom_step_erase {n h0 : Nat} (h0n : h0 < n) :
    Step (decrementFromMachine 3) (decrementFromTrace n h0 ((n - h0) + 1))
      (decrementFromTrace n h0 ((n - h0) + 2)) := by
  rw [decrementFromTrace_eq_of_succ rfl,
    decrementFromTrace_eq_of_mid (by omega) (by omega)]
  have hread : tapeAt (List.replicate h0 1 ++ List.replicate (n - h0) 2 ++ [0])
        (h0 + (n - h0) - 1) = 2 := by
    simp only [List.append_assoc]
    rw [show h0 + (n - h0) - 1 = (List.replicate h0 1).length + ((n - h0) - 1)
          from by rw [List.length_replicate]; omega,
      tapeAt_append_offset]
    exact tapeAt_replicate_append_of_lt (a := 2) (rest := [0])
      (show (n - h0) - 1 < n - h0 from by omega)
  refine ⟨2, 0, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 1
        (tapeAt (List.replicate h0 1 ++ List.replicate (n - h0) 2 ++ [0])
          (h0 + (n - h0) - 1)) =
        [(2, 0, Move.Left)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show (h0 + ((n - h0) - ((n - h0) + 2 - ((n - h0) + 1)))) - 1 =
        (h0 + (n - h0) - 1) - 1
    omega
  · show List.replicate h0 1 ++
        List.replicate ((n - h0) - ((n - h0) + 2 - ((n - h0) + 1))) 2 ++
        List.replicate ((n - h0) + 2 - ((n - h0) + 2)) 1 ++ [0, 0] =
        updateTape (List.replicate h0 1 ++ List.replicate (n - h0) 2 ++ [0])
          (h0 + (n - h0) - 1) 0
    simp only [List.append_assoc]
    rw [show h0 + (n - h0) - 1 = (List.replicate h0 1).length + ((n - h0) - 1)
          from by rw [List.length_replicate]; omega,
      updateTape_append,
      updateTape_replicate_last (a := 2) (b := 0) (rest := [0])
        (show 0 < n - h0 from by omega)]
    simp


theorem decrementFrom_step_unmark {n h0 t : Nat}
    (h1 : (n - h0) + 1 < t) (h2 : t ≤ 2 * (n - h0)) :
    Step (decrementFromMachine 3) (decrementFromTrace n h0 t)
      (decrementFromTrace n h0 (t + 1)) := by
  rw [decrementFromTrace_eq_of_mid h1 (by omega),
    decrementFromTrace_eq_of_mid (by omega) (by omega)]
  have hp : (h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1 =
      h0 + ((n - h0) - (t - ((n - h0) + 1)) - 1) := by omega
  have hread : tapeAt (List.replicate h0 1 ++
        List.replicate ((n - h0) - (t - ((n - h0) + 1))) 2 ++
        List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0])
        ((h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1) = 2 := by
    simp only [List.append_assoc]
    rw [hp, show h0 + ((n - h0) - (t - ((n - h0) + 1)) - 1) =
          (List.replicate h0 1).length + ((n - h0) - (t - ((n - h0) + 1)) - 1)
        from by rw [List.length_replicate],
      tapeAt_append_offset]
    have hlt : (n - h0) - (t - ((n - h0) + 1)) - 1 <
        (n - h0) - (t - ((n - h0) + 1)) := by omega
    exact tapeAt_replicate_append_of_lt (a := 2)
      (rest := List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0]) hlt
  refine ⟨2, 1, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 2
        (tapeAt (List.replicate h0 1 ++
          List.replicate ((n - h0) - (t - ((n - h0) + 1))) 2 ++
          List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0])
          ((h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1)) =
        [(2, 1, Move.Left)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show (h0 + ((n - h0) - ((t + 1) - ((n - h0) + 1)))) - 1 =
        ((h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1) - 1
    have hshift : (t + 1) - ((n - h0) + 1) = (t - ((n - h0) + 1)) + 1 := by omega
    rw [hshift]
    omega
  · show List.replicate h0 1 ++
        List.replicate ((n - h0) - ((t + 1) - ((n - h0) + 1))) 2 ++
        List.replicate ((t + 1) - ((n - h0) + 2)) 1 ++ [0, 0] =
        updateTape (List.replicate h0 1 ++
          List.replicate ((n - h0) - (t - ((n - h0) + 1))) 2 ++
          List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0])
          ((h0 + ((n - h0) - (t - ((n - h0) + 1)))) - 1) 1
    simp only [List.append_assoc]
    rw [hp, show h0 + ((n - h0) - (t - ((n - h0) + 1)) - 1) =
          (List.replicate h0 1).length + ((n - h0) - (t - ((n - h0) + 1)) - 1)
        from by rw [List.length_replicate],
      updateTape_append]
    have hpos : 0 < (n - h0) - (t - ((n - h0) + 1)) := by omega
    have hupd : updateTape (List.replicate ((n - h0) - (t - ((n - h0) + 1))) 2 ++
          (List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0]))
          ((n - h0) - (t - ((n - h0) + 1)) - 1) 1 =
        List.replicate ((n - h0) - (t - ((n - h0) + 1)) - 1) 2 ++
          1 :: (List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0]) :=
      updateTape_replicate_last (a := 2) (b := 1)
        (rest := List.replicate (t - ((n - h0) + 2)) 1 ++ [0, 0]) hpos
    have hexp : (n - h0) - ((t + 1) - ((n - h0) + 1)) =
        (n - h0) - (t - ((n - h0) + 1)) - 1 := by omega
    have h2exp : (t + 1) - ((n - h0) + 2) = (t - ((n - h0) + 2)) + 1 := by omega
    rw [hupd, hexp, h2exp, List.replicate_succ, List.cons_append]

theorem decrementFrom_step_return {n h0 : Nat} (h0n : 1 ≤ h0) (h0lt : h0 < n) :
    Step (decrementFromMachine 3) (decrementFromTrace n h0 (2 * (n - h0) + 1))
      (decrementFromTrace n h0 (2 * (n - h0) + 2)) := by
  rw [decrementFromTrace_eq_of_mid (by omega) (by omega),
    decrementFromTrace_eq_of_return rfl]
  have hhead : (h0 + ((n - h0) - (2 * (n - h0) + 1 - ((n - h0) + 1)))) - 1 = h0 - 1 := by omega
  have htape : List.replicate h0 1 ++
        List.replicate ((n - h0) - (2 * (n - h0) + 1 - ((n - h0) + 1))) 2 ++
        List.replicate (2 * (n - h0) + 1 - ((n - h0) + 2)) 1 ++ [0, 0] =
        List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0] := by
    have e1 : (n - h0) - (2 * (n - h0) + 1 - ((n - h0) + 1)) = 0 := by omega
    have e2 : 2 * (n - h0) + 1 - ((n - h0) + 2) = n - h0 - 1 := by omega
    rw [e1, e2, List.replicate_zero, List.append_nil]
  rw [hhead, htape]
  have hread : tapeAt (List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0])
      (h0 - 1) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, h0 = m + 1 := ⟨h0 - 1, by omega⟩
    simp only [List.append_assoc]
    exact tapeAt_replicate_append_of_lt (a := 1)
      (rest := List.replicate (n - (m + 1) - 1) 1 ++ [0, 0]) (show m < m + 1 from by omega)
  refine ⟨ 3, 1, .Right, ?_, rfl, ?_, ?_ ⟩
  · have htrans : (decrementFromMachine 3).trans 2
        (tapeAt (List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) (h0 - 1)) =
        [(3, 1, Move.Right)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show h0 = (h0 - 1) + 1
    omega
  · simp only [List.append_assoc]
    have hupd : updateTape (List.replicate h0 1 ++
          (List.replicate (n - h0 - 1) 1 ++ [0, 0])) (h0 - 1) 1 =
        List.replicate h0 1 ++ (List.replicate (n - h0 - 1) 1 ++ [0, 0]) := by
      obtain ⟨m, rfl⟩ : ∃ m, h0 = m + 1 := ⟨h0 - 1, by omega⟩
      rw [updateTape_replicate_last (a := 1) (b := 1)
        (rest := List.replicate (n - (m + 1) - 1) 1 ++ [0, 0]) (show 0 < m + 1 from by omega)]
      rw [show m + 1 - 1 = m from by omega, List.replicate_succ', List.append_assoc]
      rfl
    exact hupd.symm

theorem decrementFrom_step_accept {n h0 : Nat} (h0lt : h0 < n) :
    Step (decrementFromMachine 3) (decrementFromTrace n h0 (2 * (n - h0) + 2))
      (decrementFromTrace n h0 (2 * (n - h0) + 3)) := by
  rw [decrementFromTrace_eq_of_return rfl,
    decrementFromTrace_eq_of_gt (by omega)]
  by_cases hk1 : n - h0 = 1
  · have hread : tapeAt (List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) h0 = 0 := by
      simp only [List.append_assoc, hk1, Nat.reduceSub, List.replicate_zero, List.append_nil]
      rw [tapeAt_replicate_head]
      rfl
    refine ⟨ 4, 0, .Stay, ?_, rfl, rfl, ?_ ⟩
    · have htrans : (decrementFromMachine 3).trans 3
          (tapeAt (List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) h0) =
          [(4, 0, Move.Stay)] := by
        unfold decrementFromMachine
        rw [hread]
        simp
      rw [htrans]
      exact List.mem_singleton_self _
    · simp only [List.append_assoc, hk1, Nat.reduceSub, List.replicate_zero, List.append_nil]
      rw [updateTape_replicate_head]
      rfl
  · have hread : tapeAt (List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) h0 = 1 := by
      simp only [List.append_assoc]
      rw [tapeAt_replicate_head]
      exact tapeAt_replicate_append_of_lt (a := 1) (rest := [0, 0])
        (show 0 < n - h0 - 1 from by omega)
    refine ⟨ 4, 1, .Stay, ?_, rfl, rfl, ?_ ⟩
    · have htrans : (decrementFromMachine 3).trans 3
          (tapeAt (List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0]) h0) =
          [(4, 1, Move.Stay)] := by
        unfold decrementFromMachine
        rw [hread]
        simp
      rw [htrans]
      exact List.mem_singleton_self _
    · simp only [List.append_assoc]
      rw [updateTape_replicate_head]
      have hrep : List.replicate (n - h0 - 1) 1 = 1 :: List.replicate (n - h0 - 2) 1 := by
        obtain ⟨m, hm⟩ : ∃ m, n - h0 = m + 2 := ⟨n - h0 - 2, by omega⟩
        rw [hm]
        simp [List.replicate_succ]
      rw [hrep]
      rfl


/-- Un bloque de unos se parte en dos bloques de unos. -/
theorem replicate_split_ones {m n : Nat} (h : m ≤ n) :
    List.replicate m 1 ++ List.replicate (n - m) 1 = List.replicate n 1 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, show n - (m + 1) = (n - 1) - m from by omega]
    show 1 :: (List.replicate m 1 ++ List.replicate (n - 1 - m) 1) = List.replicate n 1
    rw [ih (by omega)]
    cases n with
    | zero => omega
    | succ n => rw [List.replicate_succ, Nat.add_sub_cancel]

/-- Componentes de la traza de decrementFromMachine: la forma
    reutilizable (como appendFrom_trace_components) para componer
    el decremento dentro de un bucle, sin exigir cabezal inicial
    0 ni AcceptingTrace. -/
theorem decrementFrom_trace_components {n h0 : Nat} (h0n : 1 ≤ h0) (h0lt : h0 < n) :
    (decrementFromTrace n h0 0).1 = (decrementFromMachine 3).start ∧
    (decrementFromTrace n h0 0).2.1 = h0 ∧
    (decrementFromTrace n h0 0).2.2 = List.replicate n 1 ∧
    (∀ t, t < 2 * (n - h0) + 3 →
      Step (decrementFromMachine 3) (decrementFromTrace n h0 t)
        (decrementFromTrace n h0 (t + 1))) ∧
    (∀ t, t < 2 * (n - h0) + 3 →
      (decrementFromTrace n h0 t).1 ≠ (decrementFromMachine 3).accept) ∧
    (∀ t, t ≤ 2 * (n - h0) + 3 →
      (decrementFromTrace n h0 t).1 < (decrementFromMachine 3).states.length) ∧
    (decrementFromTrace n h0 (2 * (n - h0) + 3)).1 = (decrementFromMachine 3).accept ∧
    (decrementFromTrace n h0 (2 * (n - h0) + 3)).2.1 = h0 ∧
    (decrementFromTrace n h0 (2 * (n - h0) + 3)).2.2 =
      List.replicate h0 1 ++ List.replicate (n - h0 - 1) 1 ++ [0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [decrementFromTrace, decrementFromMachine]
  · simp [decrementFromTrace, decrementFromMachine]
  · rw [decrementFromTrace_eq_of_le (Nat.zero_le _)]
    show List.replicate h0 1 ++ List.replicate 0 2 ++ List.replicate (n - h0 - 0) 1 =
      List.replicate n 1
    simp only [List.replicate_zero, Nat.sub_zero, List.append_nil]
    exact replicate_split_ones (Nat.le_of_lt h0lt)
  · intro t ht
    rcases (by omega : t < n - h0 ∨ t = n - h0 ∨ t = (n - h0) + 1 ∨
        ((n - h0) + 1 < t ∧ t ≤ 2 * (n - h0)) ∨ t = 2 * (n - h0) + 1 ∨
        t = 2 * (n - h0) + 2) with hlt | rfl | rfl | ⟨hgt, hle⟩ | rfl | rfl
    · exact decrementFrom_step_mark hlt
    · exact decrementFrom_step_mark_end h0lt
    · exact decrementFrom_step_erase h0lt
    · exact decrementFrom_step_unmark hgt hle
    · exact decrementFrom_step_return h0n h0lt
    · exact decrementFrom_step_accept h0lt
  · intro t ht
    rcases (by omega : t ≤ n - h0 ∨ t = (n - h0) + 1 ∨
        ((n - h0) + 1 < t ∧ t ≤ 2 * (n - h0) + 1) ∨ t = 2 * (n - h0) + 2) with
      hle | rfl | ⟨hgt, hle⟩ | rfl
    · rw [decrementFromTrace_eq_of_le hle]
      show (0 : Nat) ≠ 4
      omega
    · rw [decrementFromTrace_eq_of_succ rfl]
      show (1 : Nat) ≠ 4
      omega
    · rw [decrementFromTrace_eq_of_mid hgt hle]
      show (2 : Nat) ≠ 4
      omega
    · rw [decrementFromTrace_eq_of_return rfl]
      show (3 : Nat) ≠ 4
      omega
  · intro t ht
    rcases (by omega : t ≤ n - h0 ∨ t = (n - h0) + 1 ∨
        ((n - h0) + 1 < t ∧ t ≤ 2 * (n - h0) + 1) ∨ t = 2 * (n - h0) + 2 ∨
        t = 2 * (n - h0) + 3) with hle | rfl | ⟨hgt, hle⟩ | rfl | rfl
    · rw [decrementFromTrace_eq_of_le hle]
      show (0 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTrace_eq_of_succ rfl]
      show (1 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTrace_eq_of_mid hgt hle]
      show (2 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTrace_eq_of_return rfl]
      show (3 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTrace_eq_of_gt (by omega : 2 * (n - h0) + 2 < 2 * (n - h0) + 3)]
      show (4 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
  · rw [decrementFromTrace_eq_of_gt (by omega : 2 * (n - h0) + 2 < 2 * (n - h0) + 3)]; rfl
  · rw [decrementFromTrace_eq_of_gt (by omega : 2 * (n - h0) + 2 < 2 * (n - h0) + 3)]
  · rw [decrementFromTrace_eq_of_gt (by omega : 2 * (n - h0) + 2 < 2 * (n - h0) + 3)]

end PvsNP
