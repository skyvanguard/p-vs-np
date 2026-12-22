-- CookLevinDecrementGeneral: decremento de un bloque unario sobre
-- una cinta arbitraria. El bloque de unos vive en
-- [h0, h0 + k) y el prefijo/sufijo quedan intactos (salvo la
-- celda h0 + k, que el decremento pone a 0). Reutiliza
-- decrementFromMachine; la traza usa List.take/List.drop en vez
-- de bloques de copias.

import Formalization.CookLevinDecrementFrom

namespace PvsNP

/-- Leer una posicion interior de una concatenacion. -/
theorem tapeAt_append_of_lt {a b : List Symbol} {p : Nat} (h : p < a.length) :
    tapeAt (a ++ b) p = tapeAt a p := by
  induction a generalizing p with
  | nil => simp at h
  | cons x xs ih =>
    cases p with
    | zero => rfl
    | succ p => exact ih (p := p) (by simpa using h)

/-- Leer una posicion interior de un prefijo. -/
theorem tapeAt_take_of_lt {input : List Symbol} {h0 p : Nat} (h : p < h0) :
    tapeAt (List.take h0 input) p = tapeAt input p := by
  induction h0 generalizing input p with
  | zero => simp at h
  | succ h0 ih =>
    cases input with
    | nil => rfl
    | cons x xs =>
      cases p with
      | zero => rfl
      | succ p =>
        rw [List.take_succ_cons]
        show tapeAt (List.take h0 xs) p = tapeAt xs p
        exact ih (p := p) (by omega)

/-- Si el bloque [h0, h0 + k) es todo unos, la cinta se reconstruye
    como prefijo ++ replicate k 1 ++ sufijo. -/
theorem take_append_replicate_of_block {input : List Symbol} {h0 k : Nat}
    (h0le : h0 ≤ input.length) (hkle : h0 + k ≤ input.length)
    (hblock : ∀ p, h0 ≤ p → p < h0 + k → tapeAt input p = 1) :
    List.take h0 input ++ List.replicate k 1 ++ List.drop (h0 + k) input = input := by
  conv_rhs => rw [← List.take_append_drop (h0 + k) input]
  congr 1
  induction k generalizing h0 with
  | zero => simp [Nat.add_zero]
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    rw [ih (by omega) (by omega) (fun p hp1 hp2 => hblock p (by omega) (by omega))]
    rw [show h0 + (k + 1) = (h0 + k) + 1 from by omega, List.take_add_one]
    have hget : input[h0 + k]? = some 1 := by
      have h1 : input.getD (h0 + k) 0 = 1 := hblock (h0 + k) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD] at h1
      rw [List.getElem?_eq_getElem (by omega : h0 + k < input.length)] at h1
      simp only [Option.getD_some] at h1
      rw [List.getElem?_eq_getElem (by omega : h0 + k < input.length), h1]
    rw [hget]
    simp

/-- El sufijo despues de poner la celda h0 + k a 0. -/
abbrev decSuffix (input : List Symbol) (h0 k : Nat) : List Symbol :=
  updateTape (List.drop (h0 + k) input) 0 0

/-- Traza explicita de decrementFromMachine sobre una cinta
    arbitraria con un bloque de unos en [h0, h0 + k) (k >= 1,
    h0 >= 1). -/
def decrementFromTraceGeneral (input : List Symbol) (h0 k t : Nat) : Config :=
  if t ≤ k then
    (0, h0 + t, List.take h0 input ++ List.replicate t 2 ++ List.replicate (k - t) 1 ++
      List.drop (h0 + k) input)
  else if t = k + 1 then
    (1, h0 + k - 1, List.take h0 input ++ List.replicate k 2 ++ decSuffix input h0 k)
  else if t ≤ 2 * k + 1 then
    (2, (h0 + (k - (t - (k + 1)))) - 1,
      List.take h0 input ++ List.replicate (k - (t - (k + 1))) 2 ++
        List.replicate (t - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k)
  else if t = 2 * k + 2 then
    (3, h0, List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++ decSuffix input h0 k)
  else (4, h0, List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++ decSuffix input h0 k)

theorem decrementFromTraceGeneral_eq_of_le {input : List Symbol} {h0 k t : Nat}
    (h : t ≤ k) :
    decrementFromTraceGeneral input h0 k t =
      (0, h0 + t, List.take h0 input ++ List.replicate t 2 ++ List.replicate (k - t) 1 ++
        List.drop (h0 + k) input) := by
  simp [decrementFromTraceGeneral, h]

theorem decrementFromTraceGeneral_eq_of_succ {input : List Symbol} {h0 k t : Nat}
    (h : t = k + 1) :
    decrementFromTraceGeneral input h0 k t =
      (1, h0 + k - 1, List.take h0 input ++ List.replicate k 2 ++ decSuffix input h0 k) := by
  rw [decrementFromTraceGeneral, if_neg (by omega : ¬ (t ≤ k)), if_pos h]

theorem decrementFromTraceGeneral_eq_of_mid {input : List Symbol} {h0 k t : Nat}
    (h1 : k + 1 < t) (h2 : t ≤ 2 * k + 1) :
    decrementFromTraceGeneral input h0 k t =
      (2, (h0 + (k - (t - (k + 1)))) - 1,
        List.take h0 input ++ List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k) := by
  rw [decrementFromTraceGeneral, if_neg (by omega : ¬ (t ≤ k)),
    if_neg (by omega : ¬ t = k + 1), if_pos h2]

theorem decrementFromTraceGeneral_eq_of_return {input : List Symbol} {h0 k t : Nat}
    (h : t = 2 * k + 2) :
    decrementFromTraceGeneral input h0 k t =
      (3, h0, List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++ decSuffix input h0 k) := by
  rw [decrementFromTraceGeneral, if_neg (by omega : ¬ (t ≤ k)),
    if_neg (by omega : ¬ t = k + 1),
    if_neg (by omega : ¬ t ≤ 2 * k + 1), if_pos h]

theorem decrementFromTraceGeneral_eq_of_gt {input : List Symbol} {h0 k t : Nat}
    (h : 2 * k + 2 < t) :
    decrementFromTraceGeneral input h0 k t =
      (4, h0, List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++ decSuffix input h0 k) := by
  rw [decrementFromTraceGeneral, if_neg (by omega : ¬ (t ≤ k)),
    if_neg (by omega : ¬ t = k + 1),
    if_neg (by omega : ¬ t ≤ 2 * k + 1),
    if_neg (by omega : ¬ t = 2 * k + 2)]


/-- Marcar la celda t de un bloque de copias seguido de otro bloque
    de unos (m >= 1) con sufijo arbitrario. -/
theorem updateTape_replicate_mark_suf {t m : Nat} {rest : List Symbol}
    (hm : 1 ≤ m) :
    updateTape (List.replicate t 2 ++ (List.replicate m 1 ++ rest)) t 2 =
      List.replicate (t + 1) 2 ++ (List.replicate (m - 1) 1 ++ rest) := by
  induction t generalizing m rest with
  | zero =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.replicate_succ]
    rfl
  | succ t ih =>
    rw [List.replicate_succ,
      show (2 :: List.replicate t 2) ++ (List.replicate m 1 ++ rest) =
        [2] ++ (List.replicate t 2 ++ (List.replicate m 1 ++ rest)) from rfl]
    conv_lhs => arg 2; rw [show t + 1 = ([2] : List Symbol).length + t from by
      simp only [List.length_singleton]; omega]
    rw [updateTape_append, ih hm]
    rfl

theorem decrementFromTraceGeneral_step_mark {input : List Symbol} {h0 k t : Nat}
    (h0le : h0 ≤ input.length) (h : t < k) :
    Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k t)
      (decrementFromTraceGeneral input h0 k (t + 1)) := by
  rw [decrementFromTraceGeneral_eq_of_le (Nat.le_of_lt h),
    decrementFromTraceGeneral_eq_of_le (by omega)]
  have hread : tapeAt (List.take h0 input ++ List.replicate t 2 ++
        List.replicate (k - t) 1 ++ List.drop (h0 + k) input) (h0 + t) = 1 := by
    simp only [List.append_assoc]
    rw [show h0 + t = (List.take h0 input).length + t from by rw [List.length_take, Nat.min_eq_left h0le],
      tapeAt_append_offset]
    conv_lhs => arg 2; rw [show t = (List.replicate t 2).length from by rw [List.length_replicate]]
    rw [tapeAt_append_length,
      tapeAt_append_of_lt (show 0 < (List.replicate (k - t) 1).length from by
        rw [List.length_replicate]; omega), tapeAt_replicate_zero]
    rw [if_neg (by omega : k - t ≠ 0)]
  refine ⟨0, 2, .Right, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 0
        (tapeAt (List.take h0 input ++ List.replicate t 2 ++
          List.replicate (k - t) 1 ++ List.drop (h0 + k) input) (h0 + t)) =
        [(0, 2, Move.Right)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show h0 + (t + 1) = (h0 + t) + 1
    omega
  · show List.take h0 input ++ List.replicate (t + 1) 2 ++
        List.replicate (k - (t + 1)) 1 ++ List.drop (h0 + k) input =
        updateTape (List.take h0 input ++ List.replicate t 2 ++
          List.replicate (k - t) 1 ++ List.drop (h0 + k) input) (h0 + t) 2
    simp only [List.append_assoc]
    rw [show h0 + t = (List.take h0 input).length + t from by rw [List.length_take, Nat.min_eq_left h0le],
      updateTape_append, updateTape_replicate_mark_suf (show 1 ≤ k - t from by omega), Nat.sub_sub]

/-- Leer la cabeza del sufijo equivale a leer en la posicion. -/
theorem tapeAt_drop_zero (input : List Symbol) (n : Nat) :
    tapeAt (List.drop n input) 0 = tapeAt input n := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases input with
    | nil => rfl
    | cons x xs =>
      show tapeAt (List.drop n xs) 0 = tapeAt xs n
      exact ih xs

theorem decrementFromTraceGeneral_step_mark_end {input : List Symbol} {h0 k : Nat}
    (h0le : h0 ≤ input.length) (hk : 1 ≤ k) (hzero : tapeAt input (h0 + k) = 0) :
    Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k k)
      (decrementFromTraceGeneral input h0 k (k + 1)) := by
  rw [decrementFromTraceGeneral_eq_of_le (Nat.le_refl _),
    decrementFromTraceGeneral_eq_of_succ rfl]
  have hread : tapeAt (List.take h0 input ++ List.replicate k 2 ++
        List.replicate (k - k) 1 ++ List.drop (h0 + k) input) (h0 + k) = 0 := by
    simp only [List.append_assoc]
    conv_lhs => arg 2; rw [show h0 + k = (List.take h0 input).length + k from by
      rw [List.length_take, Nat.min_eq_left h0le]]
    rw [tapeAt_append_offset]
    conv_lhs => arg 2; rw [show k = (List.replicate k 2).length from by rw [List.length_replicate]]
    rw [tapeAt_append_length]
    simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
    rw [tapeAt_drop_zero]
    exact hzero
  refine ⟨ 1, 0, .Left, ?_, rfl, ?_, ?_ ⟩
  · have htrans : (decrementFromMachine 3).trans 0
        (tapeAt (List.take h0 input ++ List.replicate k 2 ++
          List.replicate (k - k) 1 ++ List.drop (h0 + k) input) (h0 + k)) =
        [(1, 0, Move.Left)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · rfl
  · show List.take h0 input ++ List.replicate k 2 ++ decSuffix input h0 k =
        updateTape (List.take h0 input ++ List.replicate k 2 ++
          List.replicate (k - k) 1 ++ List.drop (h0 + k) input) (h0 + k) 0
    simp only [List.append_assoc]
    conv_rhs => arg 2; rw [show h0 + k = (List.take h0 input).length + k from by
      rw [List.length_take, Nat.min_eq_left h0le]]
    rw [updateTape_append]
    congr 1
    show List.replicate k 2 ++ updateTape (List.drop (h0 + k) input) 0 0 =
      updateTape (List.replicate k 2 ++ (List.replicate (k - k) 1 ++ List.drop (h0 + k) input)) k 0
    rw [Nat.sub_self, List.replicate_zero, List.nil_append]
    conv_rhs => arg 2; rw [show k = (List.replicate k 2).length + 0 from by
      rw [List.length_replicate, Nat.add_zero]]
    rw [updateTape_append]

theorem decrementFromTraceGeneral_step_erase {input : List Symbol} {h0 k : Nat}
    (h0le : h0 ≤ input.length) (hk : 1 ≤ k) :
    Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k (k + 1))
      (decrementFromTraceGeneral input h0 k (k + 2)) := by
  rw [decrementFromTraceGeneral_eq_of_succ rfl,
    decrementFromTraceGeneral_eq_of_mid (by omega) (by omega)]
  have hread : tapeAt (List.take h0 input ++ List.replicate k 2 ++ decSuffix input h0 k)
        (h0 + k - 1) = 2 := by
    simp only [List.append_assoc]
    rw [show h0 + k - 1 = (List.take h0 input).length + (k - 1)
          from by rw [List.length_take, Nat.min_eq_left h0le]; omega,
      tapeAt_append_offset]
    exact tapeAt_replicate_append_of_lt (a := 2) (rest := decSuffix input h0 k)
      (show k - 1 < k from by omega)
  refine ⟨2, 0, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 1
        (tapeAt (List.take h0 input ++ List.replicate k 2 ++ decSuffix input h0 k)
          (h0 + k - 1)) =
        [(2, 0, Move.Left)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show (h0 + (k - ((k + 2) - (k + 1)))) - 1 = (h0 + k - 1) - 1
    omega
  · show List.take h0 input ++
        List.replicate (k - ((k + 2) - (k + 1))) 2 ++
        List.replicate ((k + 2) - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k =
        updateTape (List.take h0 input ++ List.replicate k 2 ++ decSuffix input h0 k)
          (h0 + k - 1) 0
    simp only [List.append_assoc]
    rw [show h0 + k - 1 = (List.take h0 input).length + (k - 1)
          from by rw [List.length_take, Nat.min_eq_left h0le]; omega,
      updateTape_append,
      updateTape_replicate_last (a := 2) (b := 0) (rest := decSuffix input h0 k)
        (show 0 < k from by omega)]
    simp


theorem decrementFromTraceGeneral_step_unmark {input : List Symbol} {h0 k t : Nat}
    (h0le : h0 ≤ input.length) (h1 : k + 1 < t) (h2 : t ≤ 2 * k) :
    Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k t)
      (decrementFromTraceGeneral input h0 k (t + 1)) := by
  rw [decrementFromTraceGeneral_eq_of_mid h1 (by omega),
    decrementFromTraceGeneral_eq_of_mid (by omega) (by omega)]
  have hp : (h0 + (k - (t - (k + 1)))) - 1 =
      h0 + ((k - (t - (k + 1))) - 1) := by omega
  have hread : tapeAt (List.take h0 input ++
        List.replicate (k - (t - (k + 1))) 2 ++
        List.replicate (t - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k)
        ((h0 + (k - (t - (k + 1)))) - 1) = 2 := by
    simp only [List.append_assoc]
    rw [hp]
    conv_lhs => arg 2; rw [show h0 + ((k - (t - (k + 1))) - 1) =
          (List.take h0 input).length + ((k - (t - (k + 1))) - 1) from by
      rw [List.length_take, Nat.min_eq_left h0le]]
    rw [tapeAt_append_offset]
    exact tapeAt_replicate_append_of_lt (a := 2)
      (rest := List.replicate (t - (k + 2)) 1 ++ ([0] ++ decSuffix input h0 k))
      (show (k - (t - (k + 1))) - 1 < k - (t - (k + 1)) from by omega)
  refine ⟨2, 1, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementFromMachine 3).trans 2
        (tapeAt (List.take h0 input ++
          List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k)
          ((h0 + (k - (t - (k + 1)))) - 1)) =
        [(2, 1, Move.Left)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show (h0 + (k - ((t + 1) - (k + 1)))) - 1 =
        ((h0 + (k - (t - (k + 1)))) - 1) - 1
    have hshift : (t + 1) - (k + 1) = (t - (k + 1)) + 1 := by omega
    rw [hshift]
    omega
  · show List.take h0 input ++
        List.replicate (k - ((t + 1) - (k + 1))) 2 ++
        List.replicate ((t + 1) - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k =
        updateTape (List.take h0 input ++
          List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k)
          ((h0 + (k - (t - (k + 1)))) - 1) 1
    simp only [List.append_assoc]
    rw [hp]
    conv_rhs => arg 2; rw [show h0 + ((k - (t - (k + 1))) - 1) =
          (List.take h0 input).length + ((k - (t - (k + 1))) - 1) from by
      rw [List.length_take, Nat.min_eq_left h0le]]
    rw [updateTape_append]
    have hpos : 0 < k - (t - (k + 1)) := by omega
    have hupd : updateTape (List.replicate (k - (t - (k + 1))) 2 ++
          (List.replicate (t - (k + 2)) 1 ++ ([0] ++ decSuffix input h0 k)))
          ((k - (t - (k + 1))) - 1) 1 =
        List.replicate ((k - (t - (k + 1))) - 1) 2 ++
          1 :: (List.replicate (t - (k + 2)) 1 ++ ([0] ++ decSuffix input h0 k)) :=
      updateTape_replicate_last (a := 2) (b := 1)
        (rest := List.replicate (t - (k + 2)) 1 ++ ([0] ++ decSuffix input h0 k)) hpos
    have hexp : k - ((t + 1) - (k + 1)) = (k - (t - (k + 1))) - 1 := by omega
    have h2exp : (t + 1) - (k + 2) = (t - (k + 2)) + 1 := by omega
    rw [hupd, hexp, h2exp, List.replicate_succ, List.cons_append]

/-- Escribir 1 en la ultima celda de un prefijo cuyo ultimo
    valor ya es 1 deja la cinta intacta. -/
theorem updateTape_take_last {input : List Symbol} {h0 : Nat} {rest : List Symbol}
    (h0n : 1 ≤ h0)
    (hprev : tapeAt input (h0 - 1) = 1) :
    updateTape (List.take h0 input ++ rest) (h0 - 1) 1 = List.take h0 input ++ rest := by
  induction h0 generalizing input rest with
  | zero => omega
  | succ h0 ih =>
    cases input with
    | nil => simp [tapeAt] at hprev
    | cons x xs =>
      cases h0 with
      | zero =>
        have hx : x = 1 := hprev
        rw [hx]
        rfl
      | succ h0 =>
        rw [List.take_succ_cons]
        have hprev' : tapeAt xs h0 = 1 := by
          have h1 : tapeAt (x :: xs) (h0 + 1) = 1 := by
            convert hprev using 2
            omega
          exact h1
        conv_lhs => arg 2; rw [show h0 + 1 + 1 - 1 = ([x] : List Symbol).length + (h0 + 1 - 1) from by
          simp only [List.length_singleton]; omega]
        rw [show (x :: List.take (h0 + 1) xs ++ rest) = [x] ++ (List.take (h0 + 1) xs ++ rest) from rfl,
          updateTape_append, ih (by omega) hprev']

theorem decrementFromTraceGeneral_step_return {input : List Symbol} {h0 k : Nat}
    (h0le : h0 ≤ input.length) (h0n : 1 ≤ h0) (hk : 1 ≤ k) (hprev : tapeAt input (h0 - 1) = 1) :
    Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k (2 * k + 1))
      (decrementFromTraceGeneral input h0 k (2 * k + 2)) := by
  rw [decrementFromTraceGeneral_eq_of_mid (by omega) (by omega),
    decrementFromTraceGeneral_eq_of_return rfl]
  have hhead : (h0 + (k - (2 * k + 1 - (k + 1)))) - 1 = h0 - 1 := by omega
  have htape : List.take h0 input ++
        List.replicate (k - (2 * k + 1 - (k + 1))) 2 ++
        List.replicate (2 * k + 1 - (k + 2)) 1 ++ [0] ++ decSuffix input h0 k =
        List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++ decSuffix input h0 k := by
    have e1 : k - (2 * k + 1 - (k + 1)) = 0 := by omega
    have e2 : 2 * k + 1 - (k + 2) = k - 1 := by omega
    rw [e1, e2, List.replicate_zero, List.append_nil]
  rw [hhead, htape]
  have hread : tapeAt (List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++
        decSuffix input h0 k) (h0 - 1) = 1 := by
    simp only [List.append_assoc]
    rw [tapeAt_append_of_lt (show h0 - 1 < (List.take h0 input).length from by
      rw [List.length_take, Nat.min_eq_left h0le]; omega)]
    rw [tapeAt_take_of_lt (show h0 - 1 < h0 from by omega)]
    exact hprev
  refine ⟨ 3, 1, .Right, ?_, rfl, ?_, ?_ ⟩
  · have htrans : (decrementFromMachine 3).trans 2
        (tapeAt (List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++
          decSuffix input h0 k) (h0 - 1)) =
        [(3, 1, Move.Right)] := by
      unfold decrementFromMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show h0 = (h0 - 1) + 1
    omega
  · simp only [List.append_assoc]
    exact (updateTape_take_last (rest := List.replicate (k - 1) 1 ++ ([0] ++ decSuffix input h0 k)) h0n hprev).symm

/-- Leer justo despues de un prefijo de un take. -/
theorem tapeAt_take_head {input : List Symbol} {h0 : Nat} {rest : List Symbol}
    (h0le : h0 ≤ input.length) :
    tapeAt (List.take h0 input ++ rest) h0 = tapeAt rest 0 := by
  conv_lhs => arg 2; rw [show h0 = (List.take h0 input).length + 0 from by
    rw [List.length_take, Nat.min_eq_left h0le, Nat.add_zero]]
  exact tapeAt_append_offset

/-- Escribir justo despues de un prefijo de un take. -/
theorem updateTape_take_head {input : List Symbol} {h0 : Nat} {rest : List Symbol}
    {s : Symbol} (h0le : h0 ≤ input.length) :
    updateTape (List.take h0 input ++ rest) h0 s =
      List.take h0 input ++ updateTape rest 0 s := by
  conv_lhs => arg 2; rw [show h0 = (List.take h0 input).length + 0 from by
    rw [List.length_take, Nat.min_eq_left h0le, Nat.add_zero]]
  exact updateTape_append

theorem decrementFromTraceGeneral_step_accept {input : List Symbol} {h0 k : Nat}
    (h0le : h0 ≤ input.length) (hk : 1 ≤ k) :
    Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k (2 * k + 2))
      (decrementFromTraceGeneral input h0 k (2 * k + 3)) := by
  rw [decrementFromTraceGeneral_eq_of_return rfl,
    decrementFromTraceGeneral_eq_of_gt (by omega)]
  by_cases hk1 : k = 1
  · have hread : tapeAt (List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++
        decSuffix input h0 k) h0 = 0 := by
      simp only [List.append_assoc, hk1, Nat.reduceSub, List.replicate_zero, List.append_nil]
      rw [tapeAt_take_head h0le]
      rfl
    refine ⟨4, 0, .Stay, ?_, rfl, rfl, ?_⟩
    · have htrans : (decrementFromMachine 3).trans 3
          (tapeAt (List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++
            decSuffix input h0 k) h0) =
          [(4, 0, Move.Stay)] := by
        unfold decrementFromMachine
        rw [hread]
        simp
      rw [htrans]
      exact List.mem_singleton_self _
    · simp only [List.append_assoc, hk1, Nat.reduceSub, List.replicate_zero, List.append_nil]
      rw [updateTape_take_head h0le]
      rfl
  · have hread : tapeAt (List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++
        decSuffix input h0 k) h0 = 1 := by
      simp only [List.append_assoc]
      rw [tapeAt_take_head h0le]
      exact tapeAt_replicate_append_of_lt (a := 1)
        (rest := [0] ++ decSuffix input h0 k)
        (show 0 < k - 1 from by omega)
    refine ⟨4, 1, .Stay, ?_, rfl, rfl, ?_⟩
    · have htrans : (decrementFromMachine 3).trans 3
          (tapeAt (List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++
            decSuffix input h0 k) h0) =
          [(4, 1, Move.Stay)] := by
        unfold decrementFromMachine
        rw [hread]
        simp
      rw [htrans]
      exact List.mem_singleton_self _
    · simp only [List.append_assoc]
      rw [updateTape_take_head h0le]
      have hrep : List.replicate (k - 1) 1 = 1 :: List.replicate (k - 2) 1 := by
        obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [hm]
        simp [List.replicate_succ]
      rw [hrep]
      rfl


/-- Leer justo despues del final de la cinta da el blanco. -/
theorem tapeAt_length_eq_zero (input : List Symbol) :
    tapeAt input input.length = 0 := by
  induction input with
  | nil => rfl
  | cons x xs ih =>
    show (x :: xs).getD (List.length (x :: xs)) 0 = 0
    rw [List.length_cons]
    exact ih

/-- Componentes de la traza de decrementFromMachine sobre una
    cinta arbitraria: bloque de unos en [h0, h0 + k), celda
    h0 + k nula y celda h0 - 1 igual a 1. Forma reutilizable
    para componer el decremento dentro de un bucle. -/
theorem decrementFromTraceGeneral_trace_components {input : List Symbol} {h0 k : Nat}
    (h0n : 1 ≤ h0) (h0le : h0 ≤ input.length) (hk : 1 ≤ k)
    (hblock : ∀ p, h0 ≤ p → p < h0 + k → tapeAt input p = 1)
    (hzero : tapeAt input (h0 + k) = 0)
    (hprev : tapeAt input (h0 - 1) = 1) :
    (decrementFromTraceGeneral input h0 k 0).1 = (decrementFromMachine 3).start ∧
    (decrementFromTraceGeneral input h0 k 0).2.1 = h0 ∧
    (decrementFromTraceGeneral input h0 k 0).2.2 = input ∧
    (∀ t, t < 2 * k + 3 →
      Step (decrementFromMachine 3) (decrementFromTraceGeneral input h0 k t)
        (decrementFromTraceGeneral input h0 k (t + 1))) ∧
    (∀ t, t < 2 * k + 3 →
      (decrementFromTraceGeneral input h0 k t).1 ≠ (decrementFromMachine 3).accept) ∧
    (∀ t, t ≤ 2 * k + 3 →
      (decrementFromTraceGeneral input h0 k t).1 < (decrementFromMachine 3).states.length) ∧
    (decrementFromTraceGeneral input h0 k (2 * k + 3)).1 = (decrementFromMachine 3).accept ∧
    (decrementFromTraceGeneral input h0 k (2 * k + 3)).2.1 = h0 ∧
    (decrementFromTraceGeneral input h0 k (2 * k + 3)).2.2 =
      List.take h0 input ++ List.replicate (k - 1) 1 ++ [0] ++ decSuffix input h0 k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [decrementFromTraceGeneral, decrementFromMachine]
  · simp [decrementFromTraceGeneral, decrementFromMachine]
  · rw [decrementFromTraceGeneral_eq_of_le (Nat.zero_le _)]
    show List.take h0 input ++ List.replicate 0 2 ++ List.replicate (k - 0) 1 ++
      List.drop (h0 + k) input = input
    simp only [List.replicate_zero, Nat.sub_zero, List.append_nil]
    have hkle : h0 + k ≤ input.length := by
      by_contra hlt
      have hlt' : input.length < h0 + k := Nat.lt_of_not_ge hlt
      have hb := hblock input.length h0le (by omega)
      rw [tapeAt_length_eq_zero] at hb
      exact absurd hb (by decide)
    exact take_append_replicate_of_block h0le hkle hblock
  · intro t ht
    rcases (by omega : t < k ∨ t = k ∨ t = k + 1 ∨
        (k + 1 < t ∧ t ≤ 2 * k) ∨ t = 2 * k + 1 ∨ t = 2 * k + 2) with
      hlt | rfl | rfl | ⟨hgt, hle⟩ | rfl | rfl
    · exact decrementFromTraceGeneral_step_mark h0le hlt
    · exact decrementFromTraceGeneral_step_mark_end h0le hk hzero
    · exact decrementFromTraceGeneral_step_erase h0le hk
    · exact decrementFromTraceGeneral_step_unmark h0le hgt hle
    · exact decrementFromTraceGeneral_step_return h0le h0n hk hprev
    · exact decrementFromTraceGeneral_step_accept h0le hk
  · intro t ht
    rcases (by omega : t ≤ k ∨ t = k + 1 ∨
        (k + 1 < t ∧ t ≤ 2 * k + 1) ∨ t = 2 * k + 2) with hle | rfl | ⟨hgt, hle⟩ | rfl
    · rw [decrementFromTraceGeneral_eq_of_le hle]
      show (0 : Nat) ≠ 4
      omega
    · rw [decrementFromTraceGeneral_eq_of_succ rfl]
      show (1 : Nat) ≠ 4
      omega
    · rw [decrementFromTraceGeneral_eq_of_mid hgt hle]
      show (2 : Nat) ≠ 4
      omega
    · rw [decrementFromTraceGeneral_eq_of_return rfl]
      show (3 : Nat) ≠ 4
      omega
  · intro t ht
    rcases (by omega : t ≤ k ∨ t = k + 1 ∨
        (k + 1 < t ∧ t ≤ 2 * k + 1) ∨ t = 2 * k + 2 ∨ t = 2 * k + 3) with
      hle | rfl | ⟨hgt, hle⟩ | rfl | rfl
    · rw [decrementFromTraceGeneral_eq_of_le hle]
      show (0 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTraceGeneral_eq_of_succ rfl]
      show (1 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTraceGeneral_eq_of_mid hgt hle]
      show (2 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTraceGeneral_eq_of_return rfl]
      show (3 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
    · rw [decrementFromTraceGeneral_eq_of_gt (by omega : 2 * k + 2 < 2 * k + 3)]
      show (4 : Nat) < (decrementFromMachine 3).states.length
      simp [decrementFromMachine]
  · rw [decrementFromTraceGeneral_eq_of_gt (by omega : 2 * k + 2 < 2 * k + 3)]; rfl
  · rw [decrementFromTraceGeneral_eq_of_gt (by omega : 2 * k + 2 < 2 * k + 3)]
  · rw [decrementFromTraceGeneral_eq_of_gt (by omega : 2 * k + 2 < 2 * k + 3)]

end PvsNP
