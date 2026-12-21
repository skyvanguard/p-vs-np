-- CookLevinDecrement: decremento de un contador unario y regreso
-- al origen. Prerrequisito de la maquina con bucle (iterar un
-- subprograma un numero variable de veces). Simetrica a
-- incrementReturnMachine: marca 1 -> 2 escaneando a la derecha,
-- borra la ultima celda marcada y desmarca volviendo a la
-- izquierda. En 2 * k + 2 pasos convierte replicate k 1 en
-- replicate (k - 1) 1 ++ [0, 0] y retorna el cabezal a 0.

import Formalization.CookLevinCounters
import Formalization.CookLevinSimulation

namespace PvsNP

/-- Decrementar un contador unario y volver al origen. -/
def decrementReturnMachine (L : Nat) : Machine where
  states := List.range 4
  symbols := List.range L
  start := 0
  accept := 3
  trans := fun q s => match q with
    | 0 => if s = 1 then [(0, 2, .Right)] else if s = 0 then [(1, 0, .Left)] else []
    | 1 => if s = 2 then [(2, 0, .Left)] else []
    | 2 => if s = 2 then [(2, 1, .Left)] else if s = 1 then [(3, 1, .Stay)] else if s = 0 then [(3, 0, .Stay)] else []
    | _ => []

theorem decrementReturnMachine_valid {L : Nat} (hL : 3 ≤ L) :
    (decrementReturnMachine L).Valid := by
  refine ⟨by simp [decrementReturnMachine], by simp [decrementReturnMachine],
    List.mem_range.mpr (by omega), by simp [decrementReturnMachine],
    by simp [decrementReturnMachine], ?_⟩
  intro q s _ _ tr htr
  unfold decrementReturnMachine at htr
  cases q with
  | zero =>
    by_cases h1 : s = 1
    · simp [h1] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [decrementReturnMachine], by show 2 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
    · by_cases h0 : s = 0
      · simp [h1, h0] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [decrementReturnMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · simp [h1, h0] at htr
  | succ q =>
    cases q with
    | zero =>
      by_cases h2 : s = 2
      · simp [h2] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [decrementReturnMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · simp [h2] at htr
    | succ q =>
      cases q with
      | zero =>
        by_cases h2 : s = 2
        · simp [h2] at htr
          rcases htr with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [decrementReturnMachine], by show (1 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
        · by_cases h1 : s = 1
          · simp [h2, h1] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [decrementReturnMachine], by show (1 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
          · by_cases h0 : s = 0
            · simp [h2, h1, h0] at htr
              rcases htr with ⟨rfl, rfl, rfl⟩
              exact ⟨by simp [decrementReturnMachine], by show (0 : Nat) ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
            · simp [h2, h1, h0] at htr
      | succ _ => simp at htr

theorem decrementReturnMachine_deterministic (L : Nat) :
    Deterministic (decrementReturnMachine L) := by
  intro q s
  unfold decrementReturnMachine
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
          · by_cases h0 : s = 0
            · simp [h2, h1, h0]
            · simp [h2, h1, h0]
      | succ _ => simp

/-- Traza explicita de decrementReturnMachine sobre
    `List.replicate k 1` (k ≥ 1). -/
def decrementReturnTrace (k : Nat) (t : Nat) : Config :=
  if t ≤ k then (0, t, List.replicate t 2 ++ List.replicate (k - t) 1)
  else if t = k + 1 then (1, k - 1, List.replicate k 2 ++ [0])
  else if t ≤ 2 * k + 1 then
    (2, k - 1 - (t - (k + 1)),
      List.replicate (k - (t - (k + 1))) 2 ++ List.replicate (t - (k + 2)) 1 ++ [0, 0])
  else (3, 0, List.replicate (k - 1) 1 ++ [0, 0])

theorem decrementReturnTrace_eq_of_le {k t : Nat} (h : t ≤ k) :
    decrementReturnTrace k t =
      (0, t, List.replicate t 2 ++ List.replicate (k - t) 1) := by
  simp [decrementReturnTrace, h]

theorem decrementReturnTrace_eq_of_succ {k t : Nat} (h : t = k + 1) :
    decrementReturnTrace k t = (1, k - 1, List.replicate k 2 ++ [0]) := by
  simp [decrementReturnTrace, Nat.not_le.mpr (by omega : k < t), h]

theorem decrementReturnTrace_eq_of_mid {k t : Nat}
    (h1 : k + 1 < t) (h2 : t ≤ 2 * k + 1) :
    decrementReturnTrace k t =
      (2, k - 1 - (t - (k + 1)),
        List.replicate (k - (t - (k + 1))) 2 ++ List.replicate (t - (k + 2)) 1 ++ [0, 0]) := by
  rw [decrementReturnTrace, if_neg (by omega : ¬ (t ≤ k)), if_neg (by omega : ¬ t = k + 1), if_pos h2]

theorem decrementReturnTrace_eq_of_gt {k t : Nat} (h : 2 * k + 1 < t) :
    decrementReturnTrace k t = (3, 0, List.replicate (k - 1) 1 ++ [0, 0]) := by
  rw [decrementReturnTrace, if_neg (by omega : ¬ (t ≤ k)), if_neg (by omega : ¬ t = k + 1),
    if_neg (by omega : ¬ t ≤ 2 * k + 1)]


/-- Leer una posicion interior de un bloque de copias concatenado
    a una lista arbitraria. -/
theorem tapeAt_replicate_append_of_lt {m a p : Nat} {rest : List Symbol}
    (h : p < m) : tapeAt (List.replicate m a ++ rest) p = a := by
  induction m generalizing p with
  | zero => simp at h
  | succ m ih =>
    cases p with
    | zero => rfl
    | succ p =>
      show tapeAt (List.replicate m a ++ rest) p = a
      exact ih (by omega)

theorem decrementReturn_step_mark {k t : Nat} (h : t < k) :
    Step (decrementReturnMachine 3) (decrementReturnTrace k t)
      (decrementReturnTrace k (t + 1)) := by
  rw [decrementReturnTrace_eq_of_le (Nat.le_of_lt h),
    decrementReturnTrace_eq_of_le (by omega)]
  have hread : tapeAt (List.replicate t 2 ++ List.replicate (k - t) 1) t = 1 := by
    rw [tapeAt_replicate_append, tapeAt_replicate_zero]
    rw [if_neg (by omega : k - t ≠ 0)]
  refine ⟨0, 2, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (decrementReturnMachine 3).trans 0
        (tapeAt (List.replicate t 2 ++ List.replicate (k - t) 1) t) =
        [(0, 2, Move.Right)] := by
      unfold decrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show List.replicate (t + 1) 2 ++ List.replicate (k - (t + 1)) 1 =
        updateTape (List.replicate t 2 ++ List.replicate (k - t) 1) t 2
    exact (updateTape_replicate_mark (Nat.le_of_lt h)).symm

theorem decrementReturn_step_mark_end {k : Nat} (hk : 1 ≤ k) :
    Step (decrementReturnMachine 3) (decrementReturnTrace k k)
      (decrementReturnTrace k (k + 1)) := by
  rw [decrementReturnTrace_eq_of_le (Nat.le_refl _),
    decrementReturnTrace_eq_of_succ rfl]
  have hread : tapeAt (List.replicate k 2 ++ List.replicate (k - k) 1) k = 0 := by
    rw [tapeAt_replicate_append, tapeAt_replicate_zero]
    simp
  have htape : updateTape (List.replicate k 2 ++ List.replicate (k - k) 1) k 0 =
      List.replicate k 2 ++ [0] := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.sub_self, List.replicate_zero, List.append_nil,
        updateTape_replicate_succ_length]
  refine ⟨1, 0, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementReturnMachine 3).trans 0
        (tapeAt (List.replicate k 2 ++ List.replicate (k - k) 1) k) =
        [(1, 0, Move.Left)] := by
      unfold decrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · rfl
  · show List.replicate k 2 ++ [0] =
        updateTape (List.replicate k 2 ++ List.replicate (k - k) 1) k 0
    rw [htape]


theorem decrementReturn_step_erase {k : Nat} (hk : 1 ≤ k) :
    Step (decrementReturnMachine 3) (decrementReturnTrace k (k + 1))
      (decrementReturnTrace k (k + 2)) := by
  rw [decrementReturnTrace_eq_of_succ rfl,
    decrementReturnTrace_eq_of_mid (by omega) (by omega)]
  have hread : tapeAt (List.replicate k 2 ++ [0]) (k - 1) = 2 :=
    tapeAt_replicate_append_of_lt (by omega : k - 1 < k)
  refine ⟨2, 0, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementReturnMachine 3).trans 1
        (tapeAt (List.replicate k 2 ++ [0]) (k - 1)) =
        [(2, 0, Move.Left)] := by
      unfold decrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show k - 1 - (k + 2 - (k + 1)) = k - 1 - 1
    omega
  · show List.replicate (k - (k + 2 - (k + 1))) 2 ++
        List.replicate (k + 2 - (k + 2)) 1 ++ [0, 0] =
        updateTape (List.replicate k 2 ++ [0]) (k - 1) 0
    rw [updateTape_replicate_last (by omega : 0 < k)]
    simp

theorem decrementReturn_step_unmark {k t : Nat}
    (h1 : k + 1 < t) (h2 : t ≤ 2 * k) :
    Step (decrementReturnMachine 3) (decrementReturnTrace k t)
      (decrementReturnTrace k (t + 1)) := by
  rw [decrementReturnTrace_eq_of_mid h1 (by omega),
    decrementReturnTrace_eq_of_mid (by omega) (by omega)]
  have hp : k - 1 - (t - (k + 1)) = (k - (t - (k + 1))) - 1 := by omega
  have hread : tapeAt (List.replicate (k - (t - (k + 1))) 2 ++
        List.replicate (t - (k + 2)) 1 ++ [0, 0])
        (k - 1 - (t - (k + 1))) = 2 := by
    simp only [List.append_assoc]
    rw [hp]
    have hlt : (k - (t - (k + 1))) - 1 < k - (t - (k + 1)) := by omega
    exact tapeAt_replicate_append_of_lt (a := 2) (rest := List.replicate (t - (k + 2)) 1 ++ [0, 0]) hlt
  refine ⟨2, 1, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (decrementReturnMachine 3).trans 2
        (tapeAt (List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - (k + 2)) 1 ++ [0, 0])
          (k - 1 - (t - (k + 1)))) =
        [(2, 1, Move.Left)] := by
      unfold decrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show k - 1 - ((t + 1) - (k + 1)) = (k - 1 - (t - (k + 1))) - 1
    omega
  · show List.replicate (k - ((t + 1) - (k + 1))) 2 ++
        List.replicate ((t + 1) - (k + 2)) 1 ++ [0, 0] =
        updateTape (List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - (k + 2)) 1 ++ [0, 0])
          (k - 1 - (t - (k + 1))) 1
    simp only [List.append_assoc]
    have hexp : k - ((t + 1) - (k + 1)) = (k - (t - (k + 1))) - 1 := by omega
    have h2exp : (t + 1) - (k + 2) = (t - (k + 2)) + 1 := by omega
    have hpos : 0 < k - (t - (k + 1)) := by omega
    have hupd : updateTape (List.replicate (k - (t - (k + 1))) 2 ++
          (List.replicate (t - (k + 2)) 1 ++ [0, 0]))
          ((k - (t - (k + 1))) - 1) 1 =
        List.replicate ((k - (t - (k + 1))) - 1) 2 ++
          1 :: (List.replicate (t - (k + 2)) 1 ++ [0, 0]) :=
      updateTape_replicate_last (a := 2) (b := 1) (rest := List.replicate (t - (k + 2)) 1 ++ [0, 0]) hpos
    rw [hp, hupd, hexp, h2exp, List.replicate_succ, List.cons_append]

theorem decrementReturn_step_accept {k : Nat} (hk : 1 ≤ k) :
    Step (decrementReturnMachine 3) (decrementReturnTrace k (2 * k + 1))
      (decrementReturnTrace k (2 * k + 2)) := by
  rw [decrementReturnTrace_eq_of_mid (by omega) (by omega),
    decrementReturnTrace_eq_of_gt (by omega)]
  have hhead0 : k - 1 - (2 * k + 1 - (k + 1)) = 0 := by omega
  have htape : List.replicate (k - (2 * k + 1 - (k + 1))) 2 ++
        List.replicate (2 * k + 1 - (k + 2)) 1 ++ [0, 0] =
        List.replicate (k - 1) 1 ++ [0, 0] := by
    have e1 : k - (2 * k + 1 - (k + 1)) = 0 := by omega
    have e2 : 2 * k + 1 - (k + 2) = k - 1 := by omega
    rw [e1, e2, List.replicate_zero, List.nil_append]
  rw [hhead0, htape]
  rcases Nat.eq_or_lt_of_le hk with rfl | hge
  · simp only [Nat.reduceSub, Nat.reduceAdd, List.replicate_zero, List.append_nil, List.nil_append]
    refine ⟨ 3, 0, .Stay, ?_, rfl, rfl, rfl ⟩
    have htrans : (decrementReturnMachine 3).trans 2 (tapeAt [0, 0] 0) =
        [(3, 0, Move.Stay)] := by
      unfold decrementReturnMachine
      rw [show tapeAt [0, 0] 0 = 0 from rfl]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · have hread : tapeAt (List.replicate (k - 1) 1 ++ [0, 0]) 0 = 1 :=
      tapeAt_replicate_append_of_lt (show 0 < k - 1 from by omega)
    refine ⟨ 3, 1, .Stay, ?_, rfl, rfl, ?_ ⟩
    · have htrans : (decrementReturnMachine 3).trans 2
          (tapeAt (List.replicate (k - 1) 1 ++ [0, 0]) 0) =
          [(3, 1, Move.Stay)] := by
        unfold decrementReturnMachine
        rw [hread]
        simp
      rw [htrans]
      exact List.mem_singleton_self _
    · show List.replicate (k - 1) 1 ++ [0, 0] =
          updateTape (List.replicate (k - 1) 1 ++ [0, 0]) 0 1
      have hrep : List.replicate (k - 1) 1 = 1 :: List.replicate (k - 2) 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        simp [List.replicate_succ]
      rw [hrep]
      rfl

theorem decrementReturn_acceptingTrace {k : Nat} (hk : 1 ≤ k) :
    AcceptingTrace (decrementReturnMachine 3) (List.replicate k 1) (2 * k + 2) := by
  refine ⟨decrementReturnTrace k, ?_, ?_, ?_, ?_, ?_⟩
  · simp [decrementReturnTrace, decrementReturnMachine]
  · simp [decrementReturnTrace, decrementReturnMachine]
  · rw [decrementReturnTrace_eq_of_le (Nat.zero_le _)]
    simp [List.replicate_zero, Nat.sub_zero]
  · intro t ht
    rcases (by omega : t < k ∨ t = k ∨ t = k + 1 ∨ (k + 1 < t ∧ t ≤ 2 * k) ∨ t = 2 * k + 1) with
      hlt | rfl | rfl | ⟨hgt, hle⟩ | rfl
    · exact decrementReturn_step_mark hlt
    · exact decrementReturn_step_mark_end hk
    · exact decrementReturn_step_erase hk
    · exact decrementReturn_step_unmark hgt hle
    · exact decrementReturn_step_accept hk
  · rw [decrementReturnTrace_eq_of_gt (by omega)]
    rfl

/-- decrementReturnMachine cumple ComputesInSteps0 sobre contadores
    unarios no vacios: en 2 * k + 2 pasos convierte replicate k 1
    en replicate (k - 1) 1 ++ [0, 0] y retorna el cabezal a 0. -/
theorem decrementReturnMachine_computesInSteps0 :
    ComputesInSteps0 (fun input => ∃ k, input = List.replicate k 1 ∧ 1 ≤ k)
      (decrementReturnMachine 3)
      (fun input => List.replicate (input.length - 1) 1 ++ [0, 0])
      (fun _ => 0)
      (fun len => len + 1)
      (fun len => 2 * len + 2) := by
  intro input hPin
  obtain ⟨k, hk_input, hk⟩ := hPin
  subst hk_input
  refine ⟨2 * k + 2, by rw [List.length_replicate], decrementReturnTrace k, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [decrementReturnTrace, decrementReturnMachine]
  · simp [decrementReturnTrace, decrementReturnMachine]
  · rw [decrementReturnTrace_eq_of_le (Nat.zero_le _)]
    simp [List.replicate_zero, Nat.sub_zero]
  · intro t ht
    rcases (by omega : t < k ∨ t = k ∨ t = k + 1 ∨ (k + 1 < t ∧ t ≤ 2 * k) ∨ t = 2 * k + 1) with
      hlt | rfl | rfl | ⟨hgt, hle⟩ | rfl
    · exact decrementReturn_step_mark hlt
    · exact decrementReturn_step_mark_end hk
    · exact decrementReturn_step_erase hk
    · exact decrementReturn_step_unmark hgt hle
    · exact decrementReturn_step_accept hk
  · intro u hu
    rcases (by omega : u < k ∨ u = k ∨ u = k + 1 ∨ (k + 1 < u ∧ u ≤ 2 * k + 1) ∨ u = 2 * k + 2) with
      hlt | hue | rfl | ⟨hgt, hle⟩ | rfl
    · rw [decrementReturnTrace_eq_of_le (Nat.le_of_lt hlt)]
      show (0 : Nat) ≠ 3
      omega
    · rw [hue, decrementReturnTrace_eq_of_le (Nat.le_refl k)]
      show (0 : Nat) ≠ 3
      omega
    · rw [decrementReturnTrace_eq_of_succ rfl]
      show (1 : Nat) ≠ 3
      omega
    · rw [decrementReturnTrace_eq_of_mid hgt hle]
      show (2 : Nat) ≠ 3
      omega
    · rw [decrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
      show (3 : Nat) ≠ 3
      omega
  · intro u hu
    rcases (by omega : u ≤ k ∨ u = k + 1 ∨ (k + 1 < u ∧ u ≤ 2 * k + 1) ∨ u = 2 * k + 2) with
      hle | rfl | ⟨hgt, hle2⟩ | rfl
    · rw [decrementReturnTrace_eq_of_le hle]
      show (0 : Nat) < (decrementReturnMachine 3).states.length
      simp [decrementReturnMachine]
    · rw [decrementReturnTrace_eq_of_succ rfl]
      show (1 : Nat) < (decrementReturnMachine 3).states.length
      simp [decrementReturnMachine]
    · rw [decrementReturnTrace_eq_of_mid hgt hle2]
      show (2 : Nat) < (decrementReturnMachine 3).states.length
      simp [decrementReturnMachine]
    · rw [decrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
      show (3 : Nat) < (decrementReturnMachine 3).states.length
      simp [decrementReturnMachine]
  · rw [decrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]; rfl
  · rw [decrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
  · rw [decrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
    show List.replicate (k - 1) 1 ++ [0, 0] =
      List.replicate ((List.replicate k 1).length - 1) 1 ++ [0, 0]
    rw [List.length_replicate]
  · simp [List.length_append, List.length_replicate]
    omega

end PvsNP
