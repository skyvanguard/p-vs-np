-- Cook-Levin: lemas de simulacion por maquina (notes/10 paso 3).
-- El modelo de trabajo de `CookLevinWork` mide coste estructural de
-- operaciones de lista; aqui se formalizan primitivas concretas del
-- modelo de `CookLevinDefs` que lo ligan a pasos de `Machine`, sin
-- funciones de coste abstractas. Cada primitivo lleva su traza
-- explicita y su cota de pasos. La composicion secuencial de
-- maquinas (seccion final) es la infraestructura para construir
-- una maquina que calcule `encode`.

import Formalization.CookLevinWork
import Formalization.MachineTimeDefs

namespace PvsNP

/-- El simbolo leido en la posicion `t` pertenece a la lista si `t`
    esta dentro de ella. -/
theorem tapeAt_mem {l : List Symbol} {t : Nat} (h : t < l.length) : tapeAt l t ∈ l := by
  induction l generalizing t with
  | nil => simp at h
  | cons a as ih =>
    cases t with
    | zero => simp [tapeAt]
    | succ t => exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ (by simpa using h)))

/-- Escribir el simbolo leido en su propia posicion no altera la cinta. -/
theorem updateTape_tapeAt {l : List Symbol} {t : Nat} (h : t < l.length) :
    updateTape l t (tapeAt l t) = l := by
  induction l generalizing t with
  | nil => simp at h
  | cons a as ih =>
    cases t with
    | zero => rfl
    | succ t => exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ (by simpa using h)))

/-- Fuera de la lista la cinta es el blanco `0`. -/
theorem tapeAt_length (l : List Symbol) : tapeAt l l.length = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Maquina determinista que escanea la entrada: en el estado `0`
    avanza a la derecha sin escribir; al leer el blanco pasa al
    estado de aceptacion `1` quedandose. -/
def scanRightMachine (L : Nat) : Machine where
  states := List.range 2
  symbols := List.range L
  start := 0
  accept := 1
  trans := fun q s => match q with
    | 0 => if s = 0 then [(1, 0, .Stay)] else if s < L then [(0, s, .Right)] else []
    | _ => []

theorem scanRightMachine_valid {L : Nat} (hL : 1 ≤ L) :
    (scanRightMachine L).Valid := by
  refine ⟨by simp [scanRightMachine], by simp [scanRightMachine],
    List.mem_range.mpr (by omega), by simp [scanRightMachine],
    by simp [scanRightMachine], ?_⟩
  intro q s _ _ tr htr
  unfold scanRightMachine at htr
  cases q with
  | zero =>
    by_cases hs : s = 0
    · simp [hs] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [scanRightMachine], by show 0 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
    · by_cases hlt : s < L
      · simp [hs, hlt] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [scanRightMachine], by simp [scanRightMachine, hlt]⟩
      · simp [hs, hlt] at htr
  | succ q => simp at htr

theorem scanRightMachine_deterministic (L : Nat) :
    Deterministic (scanRightMachine L) := by
  intro q s
  unfold scanRightMachine
  cases q with
  | zero => by_cases hs : s = 0 <;> by_cases hlt : s < L <;> simp [hs, hlt]
  | succ _ => simp

/-- Traza explicita de `scanRightMachine`. -/
def scanTrace (input : List Symbol) (t : Nat) : Config :=
  if t ≤ input.length then (0, t, input)
  else (1, input.length, updateTape input input.length 0)

theorem scanTrace_eq_of_le {input : List Symbol} {t : Nat} (h : t ≤ input.length) :
    scanTrace input t = (0, t, input) := by simp [scanTrace, h]

theorem scanTrace_eq_of_lt {input : List Symbol} {t : Nat} (h : input.length < t) :
    scanTrace input t = (1, input.length, updateTape input input.length 0) := by
  simp [scanTrace, Nat.not_le.mpr h]

theorem scanRight_step_of_lt {input : List Symbol} {L : Nat} {t : Nat}
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) (h : t < input.length) :
    Step (scanRightMachine L) (scanTrace input t) (scanTrace input (t + 1)) := by
  rw [scanTrace_eq_of_le (Nat.le_of_lt h), scanTrace_eq_of_le (by omega)]
  have hmem : tapeAt input t ∈ input := tapeAt_mem h
  have hlt : 0 < tapeAt input t ∧ tapeAt input t < L := hin _ hmem
  refine ⟨0, tapeAt input t, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (scanRightMachine L).trans 0 (tapeAt input t) =
        [(0, tapeAt input t, Move.Right)] := by
      unfold scanRightMachine
      simp [hlt.1.ne', hlt.2]
    rw [htrans]
    exact List.mem_singleton_self _
  · show input = updateTape input t (tapeAt input t)
    exact (updateTape_tapeAt h).symm

theorem scanRight_step_length {input : List Symbol} {L : Nat} :
    Step (scanRightMachine L) (scanTrace input input.length)
      (scanTrace input (input.length + 1)) := by
  rw [scanTrace_eq_of_le (Nat.le_refl _), scanTrace_eq_of_lt (Nat.lt_succ_self _)]
  refine ⟨1, 0, .Stay, ?_, rfl, rfl, rfl⟩
  have htrans : (scanRightMachine L).trans 0 (tapeAt input input.length) =
      [(1, 0, Move.Stay)] := by
    unfold scanRightMachine
    rw [tapeAt_length]
    simp
  rw [htrans]
  exact List.mem_singleton_self _

theorem scanRight_acceptingTrace {input : List Symbol} {L : Nat}
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) :
    AcceptingTrace (scanRightMachine L) input (input.length + 1) := by
  refine ⟨scanTrace input, ?_, ?_, ?_, ?_, ?_⟩
  · simp [scanTrace, scanRightMachine]
  · simp [scanTrace, scanRightMachine]
  · rw [scanTrace_eq_of_le (Nat.zero_le _)]
    intro p; rfl
  · intro t ht
    rcases Nat.lt_or_ge t input.length with hlt | hge
    · exact scanRight_step_of_lt hin hlt
    · have : t = input.length := by omega
      rw [this]
      exact scanRight_step_length
  · simp [scanTrace, scanRightMachine, Nat.lt_succ_self]

/-- Coste de la simulacion: los pasos de la traza de escaneo son
    dominados por el coste de una pasada del modelo de trabajo. -/
theorem scanSteps_le_flatMapWork {α : Type} (f : α → Nat) (l : List α) :
    l.length + 1 ≤ flatMapWork f l + 1 := by
  unfold flatMapWork
  omega

/-- Segundo primitivo: anadir un simbolo `c` al final de la cinta. -/
def appendMachine (L c : Nat) : Machine where
  states := List.range 2
  symbols := List.range L
  start := 0
  accept := 1
  trans := fun q s => match q with
    | 0 => if s = 0 then [(1, c, .Stay)] else if s < L then [(0, s, .Right)] else []
    | _ => []

theorem appendMachine_valid {L c : Nat} (hL : 1 ≤ L) (hc : c < L) :
    (appendMachine L c).Valid := by
  refine ⟨by simp [appendMachine], by simp [appendMachine],
    List.mem_range.mpr (by omega), by simp [appendMachine],
    by simp [appendMachine], ?_⟩
  intro q s _ _ tr htr
  unfold appendMachine at htr
  cases q with
  | zero =>
    by_cases hs : s = 0
    · simp [hs] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [appendMachine], by simp [appendMachine, hc]⟩
    · by_cases hlt : s < L
      · simp [hs, hlt] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [appendMachine], by simp [appendMachine, hlt]⟩
      · simp [hs, hlt] at htr
  | succ q => simp at htr

theorem appendMachine_deterministic (L c : Nat) :
    Deterministic (appendMachine L c) := by
  intro q s
  unfold appendMachine
  cases q with
  | zero => by_cases hs : s = 0 <;> by_cases hlt : s < L <;> simp [hs, hlt]
  | succ _ => simp

/-- Traza explicita de `appendMachine`. -/
def appendTrace (input : List Symbol) (c : Nat) (t : Nat) : Config :=
  if t ≤ input.length then (0, t, input)
  else (1, input.length, updateTape input input.length c)

theorem appendTrace_eq_of_le {input : List Symbol} {c t : Nat} (h : t ≤ input.length) :
    appendTrace input c t = (0, t, input) := by simp [appendTrace, h]

theorem appendTrace_eq_of_lt {input : List Symbol} {c t : Nat} (h : input.length < t) :
    appendTrace input c t = (1, input.length, updateTape input input.length c) := by
  simp [appendTrace, Nat.not_le.mpr h]

theorem append_step_of_lt {input : List Symbol} {L c : Nat} {t : Nat}
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) (h : t < input.length) :
    Step (appendMachine L c) (appendTrace input c t) (appendTrace input c (t + 1)) := by
  rw [appendTrace_eq_of_le (Nat.le_of_lt h), appendTrace_eq_of_le (by omega)]
  have hmem : tapeAt input t ∈ input := tapeAt_mem h
  have hlt : 0 < tapeAt input t ∧ tapeAt input t < L := hin _ hmem
  refine ⟨0, tapeAt input t, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (appendMachine L c).trans 0 (tapeAt input t) =
        [(0, tapeAt input t, Move.Right)] := by
      unfold appendMachine
      simp [hlt.1.ne', hlt.2]
    rw [htrans]
    exact List.mem_singleton_self _
  · show input = updateTape input t (tapeAt input t)
    exact (updateTape_tapeAt h).symm

theorem append_step_length {input : List Symbol} {L c : Nat} :
    Step (appendMachine L c) (appendTrace input c input.length)
      (appendTrace input c (input.length + 1)) := by
  rw [appendTrace_eq_of_le (Nat.le_refl _), appendTrace_eq_of_lt (Nat.lt_succ_self _)]
  refine ⟨1, c, .Stay, ?_, rfl, rfl, rfl⟩
  have htrans : (appendMachine L c).trans 0 (tapeAt input input.length) =
      [(1, c, Move.Stay)] := by
    unfold appendMachine
    rw [tapeAt_length]
    simp
  rw [htrans]
  exact List.mem_singleton_self _

theorem append_acceptingTrace {input : List Symbol} {L c : Nat}
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) :
    AcceptingTrace (appendMachine L c) input (input.length + 1) := by
  refine ⟨appendTrace input c, ?_, ?_, ?_, ?_, ?_⟩
  · simp [appendTrace, appendMachine]
  · simp [appendTrace, appendMachine]
  · rw [appendTrace_eq_of_le (Nat.zero_le _)]
    intro p; rfl
  · intro t ht
    rcases Nat.lt_or_ge t input.length with hlt | hge
    · exact append_step_of_lt hin hlt
    · have : t = input.length := by omega
      rw [this]
      exact append_step_length
  · simp [appendTrace, appendMachine, Nat.lt_succ_self]

/-- Escribir en la posicion `l.length` una lista de copias de `a`
    anade una copia mas. -/
theorem updateTape_replicate_length (a k : Nat) :
    updateTape (List.replicate k a) k a = List.replicate (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (a :: ·) ih

/-- Corolario: `appendMachine 2 1` incrementa un contador unario. -/
theorem increment_acceptingTrace (k : Nat) :
    AcceptingTrace (appendMachine 2 1) (List.replicate k 1) (k + 1) := by
  have hin : ∀ s ∈ List.replicate k 1, 0 < s ∧ s < 2 := by
    intro s hs
    rw [List.mem_replicate] at hs
    obtain ⟨_, rfl⟩ := hs
    exact ⟨by omega, by omega⟩
  have h := append_acceptingTrace (c := 1) hin
  rw [List.length_replicate] at h
  exact h

theorem increment_final_config (k : Nat) :
    appendTrace (List.replicate k 1) 1 (k + 1) =
      (1, k, List.replicate (k + 1) 1) := by
  have hlen : appendTrace (List.replicate k 1) 1 (k + 1) =
      appendTrace (List.replicate k 1) 1 ((List.replicate k 1).length + 1) := by
    rw [List.length_replicate]
  rw [hlen, appendTrace_eq_of_lt (Nat.lt_succ_self _), List.length_replicate,
    updateTape_replicate_length]

/-- Leer en la frontera entre dos listas concatenadas equivale a
    leer en la segunda. -/
theorem tapeAt_append_length (xs ys : List Symbol) :
    tapeAt (xs ++ ys) xs.length = tapeAt ys 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Leer la primera celda de una lista de copias. -/
theorem tapeAt_replicate_zero (m a : Nat) :
    tapeAt (List.replicate m a) 0 = if m = 0 then 0 else a := by
  cases m with
  | zero => rfl
  | succ m => rfl

/-- Leer en la frontera de dos listas de copias. -/
theorem tapeAt_replicate_append (t m a b : Nat) :
    tapeAt (List.replicate t a ++ List.replicate m b) t =
      tapeAt (List.replicate m b) 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ]
    show tapeAt (a :: (List.replicate t a ++ List.replicate m b)) (t + 1) = _
    exact ih

/-- Marcar la celda `t` de una cinta parcialmente marcada. -/
theorem updateTape_replicate_mark {k t : Nat} (h : t ≤ k) :
    updateTape (List.replicate t 2 ++ List.replicate (k - t) 1) t 2 =
      List.replicate (t + 1) 2 ++ List.replicate (k - (t + 1)) 1 := by
  induction t generalizing k with
  | zero =>
    rw [show List.replicate 0 2 = ([] : List Symbol) from rfl, List.nil_append]
    cases k with
    | zero => rfl
    | succ k =>
      rw [show List.replicate (Nat.succ k - 0) 1 = 1 :: List.replicate k 1 from by
        rw [Nat.sub_zero, List.replicate_succ]]
      rfl
  | succ t ih =>
    have hk : t ≤ k - 1 := by omega
    rw [List.replicate_succ]
    show updateTape (2 :: (List.replicate t 2 ++ List.replicate (k - (t + 1)) 1)) (t + 1) 2 = _
    rw [show updateTape (2 :: (List.replicate t 2 ++ List.replicate (k - (t + 1)) 1)) (t + 1) 2 =
        2 :: updateTape (List.replicate t 2 ++ List.replicate (k - (t + 1)) 1) t 2 from rfl]
    have hsub2 : k - (t + 1) = k - 1 - t := by omega
    rw [hsub2]
    have hrec : updateTape (List.replicate t 2 ++ List.replicate (k - 1 - t) 1) t 2 =
        List.replicate (t + 1) 2 ++ List.replicate (k - 1 - (t + 1)) 1 := ih hk
    rw [hrec]
    have hsub : k - 1 - (t + 1) = k - (t + 1 + 1) := by omega
    rw [hsub, List.replicate_succ]
    rfl

/-- Tercer primitivo: marcar las celdas `1` como `2` al escanear. -/
def markMachine (L : Nat) : Machine where
  states := List.range 2
  symbols := List.range L
  start := 0
  accept := 1
  trans := fun q s => match q with
    | 0 => if s = 1 then [(0, 2, .Right)] else if s = 0 then [(1, 0, .Stay)] else []
    | _ => []

theorem markMachine_valid {L : Nat} (hL : 3 ≤ L) : (markMachine L).Valid := by
  refine ⟨by simp [markMachine], by simp [markMachine],
    List.mem_range.mpr (by omega), by simp [markMachine],
    by simp [markMachine], ?_⟩
  intro q s _ _ tr htr
  unfold markMachine at htr
  cases q with
  | zero =>
    by_cases h1 : s = 1
    · simp [h1] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [markMachine], by show 2 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
    · by_cases h0 : s = 0
      · simp [h1, h0] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [markMachine], by show 0 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · simp [h1, h0] at htr
  | succ q => simp at htr

theorem markMachine_deterministic (L : Nat) : Deterministic (markMachine L) := by
  intro q s
  unfold markMachine
  cases q with
  | zero => by_cases h1 : s = 1 <;> by_cases h0 : s = 0 <;> simp [h1, h0]
  | succ _ => simp

/-- Traza explicita de `markMachine` sobre `List.replicate k 1`. -/
def markTrace (k : Nat) (t : Nat) : Config :=
  if t ≤ k then (0, t, List.replicate t 2 ++ List.replicate (k - t) 1)
  else (1, k, updateTape (List.replicate k 2) k 0)

theorem markTrace_eq_of_le {k t : Nat} (h : t ≤ k) :
    markTrace k t = (0, t, List.replicate t 2 ++ List.replicate (k - t) 1) := by
  simp [markTrace, h]

theorem markTrace_eq_of_lt {k t : Nat} (h : k < t) :
    markTrace k t = (1, k, updateTape (List.replicate k 2) k 0) := by
  simp [markTrace, Nat.not_le.mpr h]

theorem mark_step_of_lt {k t : Nat} (h : t < k) :
    Step (markMachine 3) (markTrace k t) (markTrace k (t + 1)) := by
  rw [markTrace_eq_of_le (Nat.le_of_lt h), markTrace_eq_of_le (by omega)]
  have hread : tapeAt (List.replicate t 2 ++ List.replicate (k - t) 1) t = 1 := by
    rw [tapeAt_replicate_append, tapeAt_replicate_zero]
    rw [if_neg (by omega : k - t ≠ 0)]
  refine ⟨0, 2, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (markMachine 3).trans 0
        (tapeAt (List.replicate t 2 ++ List.replicate (k - t) 1) t) =
        [(0, 2, Move.Right)] := by
      unfold markMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show List.replicate (t + 1) 2 ++ List.replicate (k - (t + 1)) 1 =
        updateTape (List.replicate t 2 ++ List.replicate (k - t) 1) t 2
    exact (updateTape_replicate_mark (Nat.le_of_lt h)).symm

theorem mark_step_length (k : Nat) :
    Step (markMachine 3) (markTrace k k) (markTrace k (k + 1)) := by
  rw [markTrace_eq_of_le (Nat.le_refl _), markTrace_eq_of_lt (Nat.lt_succ_self _)]
  have hread : tapeAt (List.replicate k 2 ++ List.replicate (k - k) 1) k = 0 := by
    rw [tapeAt_replicate_append, tapeAt_replicate_zero]
    simp
  refine ⟨1, 0, .Stay, ?_, rfl, rfl, ?_⟩
  · have htrans : (markMachine 3).trans 0
        (tapeAt (List.replicate k 2 ++ List.replicate (k - k) 1) k) =
        [(1, 0, Move.Stay)] := by
      unfold markMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show updateTape (List.replicate k 2) k 0 =
        updateTape (List.replicate k 2 ++ List.replicate (k - k) 1) k 0
    rw [Nat.sub_self, List.replicate_zero, List.append_nil]

theorem mark_acceptingTrace (k : Nat) :
    AcceptingTrace (markMachine 3) (List.replicate k 1) (k + 1) := by
  refine ⟨markTrace k, ?_, ?_, ?_, ?_, ?_⟩
  · simp [markTrace, markMachine]
  · simp [markTrace, markMachine]
  · rw [markTrace_eq_of_le (Nat.zero_le _)]
    simp [List.replicate_zero, Nat.sub_zero]
  · intro t ht
    rcases Nat.lt_or_ge t k with hlt | hge
    · exact mark_step_of_lt hlt
    · have : t = k := by omega
      rw [this]
      exact mark_step_length k
  · simp [markTrace, markMachine, Nat.lt_succ_self]

/-- Leer la ultima celda de un bloque de copias. -/
theorem tapeAt_replicate_last {m a : Nat} {rest : List Symbol} (h : 0 < m) :
    tapeAt (List.replicate m a ++ rest) (m - 1) = a := by
  induction m with
  | zero => exact absurd h (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [List.replicate_succ]
      show tapeAt (a :: (List.replicate (m + 1) a ++ rest)) (m + 1) = a
      exact ih (by omega)

/-- Escribir en la ultima celda de un bloque de copias. -/
theorem updateTape_replicate_last {m : Nat} {a b : Nat} {rest : List Symbol}
    (h : 0 < m) :
    updateTape (List.replicate m a ++ rest) (m - 1) b =
      List.replicate (m - 1) a ++ b :: rest := by
  induction m with
  | zero => exact absurd h (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [List.replicate_succ]
      show updateTape (a :: (List.replicate (m + 1) a ++ rest)) (m + 1) b = _
      rw [show updateTape (a :: (List.replicate (m + 1) a ++ rest)) (m + 1) b =
          a :: updateTape (List.replicate (m + 1) a ++ rest) m b from rfl]
      show a :: updateTape (List.replicate (m + 1) a ++ rest) (m + 1 - 1) b =
        List.replicate (m + 1 + 1 - 1) a ++ b :: rest
      have hrec := ih (by omega : 0 < m + 1)
      rw [hrec]
      show a :: (List.replicate m a ++ b :: rest) = List.replicate (m + 1) a ++ b :: rest
      rw [List.replicate_succ]
      rfl

/-- Escribir al final de una lista de copias la anade una celda. -/
theorem updateTape_replicate_succ_length (m a b : Nat) :
    updateTape (List.replicate m a) m b = List.replicate m a ++ [b] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    show updateTape (a :: List.replicate m a) (m + 1) b = (a :: List.replicate m a) ++ [b]
    rw [show updateTape (a :: List.replicate m a) (m + 1) b =
        a :: updateTape (List.replicate m a) m b from rfl, ih]
    rfl

/-- Cuarto primitivo: incrementar un contador unario y volver al
    origen. -/
def incrementReturnMachine (L : Nat) : Machine where
  states := List.range 3
  symbols := List.range L
  start := 0
  accept := 2
  trans := fun q s => match q with
    | 0 => if s = 1 then [(0, 2, .Right)] else if s = 0 then [(1, 1, .Left)] else []
    | 1 => if s = 2 then [(1, 1, .Left)] else if s = 1 then [(2, 1, .Stay)] else []
    | _ => []

theorem incrementReturnMachine_valid {L : Nat} (hL : 3 ≤ L) :
    (incrementReturnMachine L).Valid := by
  refine ⟨by simp [incrementReturnMachine], by simp [incrementReturnMachine],
    List.mem_range.mpr (by omega), by simp [incrementReturnMachine],
    by simp [incrementReturnMachine], ?_⟩
  intro q s _ _ tr htr
  unfold incrementReturnMachine at htr
  cases q with
  | zero =>
    by_cases h1 : s = 1
    · simp [h1] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [incrementReturnMachine], by show 2 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
    · by_cases h0 : s = 0
      · simp [h1, h0] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [incrementReturnMachine], by show 1 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · simp [h1, h0] at htr
  | succ q =>
    cases q with
    | zero =>
      by_cases h2 : s = 2
      · simp [h2] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [incrementReturnMachine], by show 1 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
      · by_cases h1 : s = 1
        · simp [h2, h1] at htr
          rcases htr with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [incrementReturnMachine], by show 1 ∈ List.range L; exact List.mem_range.mpr (by omega)⟩
        · simp [h2, h1] at htr
    | succ _ => simp at htr

theorem incrementReturnMachine_deterministic (L : Nat) :
    Deterministic (incrementReturnMachine L) := by
  intro q s
  unfold incrementReturnMachine
  cases q with
  | zero => by_cases h1 : s = 1 <;> by_cases h0 : s = 0 <;> simp [h1, h0]
  | succ q =>
    cases q with
    | zero => by_cases h2 : s = 2 <;> by_cases h1 : s = 1 <;> simp [h2, h1]
    | succ _ => simp

/-- Traza explicita de `incrementReturnMachine` sobre
    `List.replicate k 1`. -/
def incrementReturnTrace (k : Nat) (t : Nat) : Config :=
  if t ≤ k then (0, t, List.replicate t 2 ++ List.replicate (k - t) 1)
  else if t ≤ 2 * k + 1 then
    (1, k - 1 - (t - (k + 1)),
      List.replicate (k - (t - (k + 1))) 2 ++ List.replicate (t - k) 1)
  else (2, 0, List.replicate (k + 1) 1)

theorem incrementReturnTrace_eq_of_le {k t : Nat} (h : t ≤ k) :
    incrementReturnTrace k t =
      (0, t, List.replicate t 2 ++ List.replicate (k - t) 1) := by
  simp [incrementReturnTrace, h]

theorem incrementReturnTrace_eq_of_mid {k t : Nat}
    (h1 : k < t) (h2 : t ≤ 2 * k + 1) :
    incrementReturnTrace k t =
      (1, k - 1 - (t - (k + 1)),
        List.replicate (k - (t - (k + 1))) 2 ++ List.replicate (t - k) 1) := by
  simp [incrementReturnTrace, Nat.not_le.mpr h1, h2]

theorem incrementReturnTrace_eq_of_gt {k t : Nat} (h : 2 * k + 1 < t) :
    incrementReturnTrace k t = (2, 0, List.replicate (k + 1) 1) := by
  simp [incrementReturnTrace, Nat.not_le.mpr (show k < t by omega), Nat.not_le.mpr h]

theorem incrementReturn_step_mark {k t : Nat} (h : t < k) :
    Step (incrementReturnMachine 3) (incrementReturnTrace k t)
      (incrementReturnTrace k (t + 1)) := by
  rw [incrementReturnTrace_eq_of_le (Nat.le_of_lt h),
    incrementReturnTrace_eq_of_le (by omega)]
  have hread : tapeAt (List.replicate t 2 ++ List.replicate (k - t) 1) t = 1 := by
    rw [tapeAt_replicate_append, tapeAt_replicate_zero]
    rw [if_neg (by omega : k - t ≠ 0)]
  refine ⟨0, 2, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (incrementReturnMachine 3).trans 0
        (tapeAt (List.replicate t 2 ++ List.replicate (k - t) 1) t) =
        [(0, 2, Move.Right)] := by
      unfold incrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show List.replicate (t + 1) 2 ++ List.replicate (k - (t + 1)) 1 =
        updateTape (List.replicate t 2 ++ List.replicate (k - t) 1) t 2
    exact (updateTape_replicate_mark (Nat.le_of_lt h)).symm

theorem incrementReturn_step_increment (k : Nat) :
    Step (incrementReturnMachine 3) (incrementReturnTrace k k)
      (incrementReturnTrace k (k + 1)) := by
  rw [incrementReturnTrace_eq_of_le (Nat.le_refl _),
    incrementReturnTrace_eq_of_mid (by omega) (by omega)]
  have hread : tapeAt (List.replicate k 2 ++ List.replicate (k - k) 1) k = 0 := by
    rw [tapeAt_replicate_append, tapeAt_replicate_zero]
    simp
  have htape : updateTape (List.replicate k 2 ++ List.replicate (k - k) 1) k 1 =
      List.replicate k 2 ++ List.replicate 1 1 := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.sub_self, List.replicate_zero, List.append_nil,
        updateTape_replicate_succ_length]
      rfl
  refine ⟨1, 1, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (incrementReturnMachine 3).trans 0
        (tapeAt (List.replicate k 2 ++ List.replicate (k - k) 1) k) =
        [(1, 1, Move.Left)] := by
      unfold incrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show k - 1 - (k + 1 - (k + 1)) = k - 1
    omega
  · show List.replicate (k - (k + 1 - (k + 1))) 2 ++ List.replicate (k + 1 - k) 1 =
        updateTape (List.replicate k 2 ++ List.replicate (k - k) 1) k 1
    rw [htape]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_cancel_left]

theorem incrementReturn_step_unmark {k t : Nat}
    (h1 : k < t) (h2 : t < 2 * k + 1) :
    Step (incrementReturnMachine 3) (incrementReturnTrace k t)
      (incrementReturnTrace k (t + 1)) := by
  rw [incrementReturnTrace_eq_of_mid h1 (by omega),
    incrementReturnTrace_eq_of_mid (by omega) (by omega)]
  have hread : tapeAt (List.replicate (k - (t - (k + 1))) 2 ++
      List.replicate (t - k) 1) (k - 1 - (t - (k + 1))) = 2 := by
    have hpos : k - 1 - (t - (k + 1)) = (k - (t - (k + 1))) - 1 := by omega
    rw [hpos]
    exact tapeAt_replicate_last (by omega)
  refine ⟨1, 1, .Left, ?_, rfl, ?_, ?_⟩
  · have htrans : (incrementReturnMachine 3).trans 1
        (tapeAt (List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - k) 1) (k - 1 - (t - (k + 1)))) =
        [(1, 1, Move.Left)] := by
      unfold incrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show k - 1 - (t + 1 - (k + 1)) = k - 1 - (t - (k + 1)) - 1
    omega
  · show List.replicate (k - (t + 1 - (k + 1))) 2 ++ List.replicate (t + 1 - k) 1 =
        updateTape (List.replicate (k - (t - (k + 1))) 2 ++
          List.replicate (t - k) 1) (k - 1 - (t - (k + 1))) 1
    have hpos : k - 1 - (t - (k + 1)) = (k - (t - (k + 1))) - 1 := by omega
    have hrec := updateTape_replicate_last (m := k - (t - (k + 1))) (a := 2) (b := 1)
      (rest := List.replicate (t - k) 1) (by omega)
    rw [hpos, hrec]
    congr 1
    · congr 1; omega
    · rw [show t + 1 - k = (t - k) + 1 from by omega, List.replicate_succ]

theorem incrementReturn_step_accept (k : Nat) :
    Step (incrementReturnMachine 3) (incrementReturnTrace k (2 * k + 1))
      (incrementReturnTrace k (2 * k + 2)) := by
  rw [incrementReturnTrace_eq_of_mid (by omega) (by omega),
    incrementReturnTrace_eq_of_gt (by omega)]
  have hread : tapeAt (List.replicate (k - (2 * k + 1 - (k + 1))) 2 ++
      List.replicate (2 * k + 1 - k) 1) (k - 1 - (2 * k + 1 - (k + 1))) = 1 := by
    have h1 : k - (2 * k + 1 - (k + 1)) = 0 := by omega
    have h2 : k - 1 - (2 * k + 1 - (k + 1)) = 0 := by omega
    rw [h1, h2, List.replicate_zero, List.nil_append, tapeAt_replicate_zero]
    rw [if_neg (by omega : 2 * k + 1 - k ≠ 0)]
  refine ⟨2, 1, .Stay, ?_, rfl, ?_, ?_⟩
  · have htrans : (incrementReturnMachine 3).trans 1
        (tapeAt (List.replicate (k - (2 * k + 1 - (k + 1))) 2 ++
          List.replicate (2 * k + 1 - k) 1) (k - 1 - (2 * k + 1 - (k + 1)))) =
        [(2, 1, Move.Stay)] := by
      unfold incrementReturnMachine
      rw [hread]
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · show (0 : Nat) = k - 1 - (2 * k + 1 - (k + 1))
    omega
  · show List.replicate (k + 1) 1 =
        updateTape (List.replicate (k - (2 * k + 1 - (k + 1))) 2 ++
          List.replicate (2 * k + 1 - k) 1) (k - 1 - (2 * k + 1 - (k + 1))) 1
    have h1 : k - (2 * k + 1 - (k + 1)) = 0 := by omega
    have h2 : k - 1 - (2 * k + 1 - (k + 1)) = 0 := by omega
    have h3 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1, h2, List.replicate_zero, List.nil_append, h3]
    rfl

theorem incrementReturn_acceptingTrace (k : Nat) :
    AcceptingTrace (incrementReturnMachine 3) (List.replicate k 1) (2 * k + 2) := by
  refine ⟨incrementReturnTrace k, ?_, ?_, ?_, ?_, ?_⟩
  · simp [incrementReturnTrace, incrementReturnMachine]
  · simp [incrementReturnTrace, incrementReturnMachine]
  · rw [incrementReturnTrace_eq_of_le (Nat.zero_le _)]
    simp [List.replicate_zero, Nat.sub_zero]
  · intro t ht
    rcases Nat.lt_or_ge t k with hlt | hge
    · exact incrementReturn_step_mark hlt
    · rcases Nat.lt_or_ge t (2 * k + 1) with hlt2 | hge2
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · exact incrementReturn_step_increment k
        · exact incrementReturn_step_unmark hgt hlt2
      · have : t = 2 * k + 1 := by omega
        rw [this]
        exact incrementReturn_step_accept k
  · rw [incrementReturnTrace_eq_of_gt (by omega)]
    rfl

theorem incrementReturn_final_config (k : Nat) :
    incrementReturnTrace k (2 * k + 2) = (2, 0, List.replicate (k + 1) 1) :=
  incrementReturnTrace_eq_of_gt (by omega)

/-- Codificacion de un movimiento como simbolo: `Left` es `0`,
    `Right` es `1` y `Stay` es `2`. -/
def moveCode : Move → Nat
  | .Left => 0
  | .Right => 1
  | .Stay => 2

/-- Decodificacion de un simbolo como movimiento (`2` o mas es `Stay`). -/
def moveOfCode : Nat → Move
  | 0 => .Left
  | 1 => .Right
  | _ => .Stay

theorem moveOfCode_moveCode (mv : Move) : moveOfCode (moveCode mv) = mv := by
  cases mv <;> rfl

/-- Quinto primitivo: verificar una unica entrada de transicion.
    La entrada de la cinta es `[q', s', moveCode mv, 0]`; la maquina
    (parametrizada por el objetivo `(q', s', p, p')`) acepta en
    exactamente `4` pasos si la entrada codifica una transicion
    `(q', s', mv)` con `moveHead p mv = p'`; en caso contrario pasa
    al estado de rechazo `5` (sin transiciones). -/
def checkTransitionMachine (q' s' p p' : Nat) : Machine where
  states := List.range 6
  symbols := List.range (max (max q' s') 2 + 1)
  start := 0
  accept := 4
  trans := fun q s => match q with
    | 0 => if s = q' then [(1, s, .Right)] else [(5, s, .Stay)]
    | 1 => if s = s' then [(2, s, .Right)] else [(5, s, .Stay)]
    | 2 => if moveHead p (moveOfCode s) = p' then [(3, s, .Right)] else [(5, s, .Stay)]
    | 3 => if s = 0 then [(4, s, .Stay)] else [(5, s, .Stay)]
    | _ => []

theorem checkTransitionMachine_valid (q' s' p p' : Nat) :
    (checkTransitionMachine q' s' p p').Valid := by
  have hL : max (max q' s') 2 + 1 > 0 := by omega
  refine ⟨by simp [checkTransitionMachine], by simp [checkTransitionMachine],
    List.mem_range.mpr hL, by simp [checkTransitionMachine],
    by simp [checkTransitionMachine], ?_⟩
  intro q s _ hs_mem tr htr
  unfold checkTransitionMachine at htr
  have hsym : ∀ x : Nat, x < max (max q' s') 2 + 1 →
      x ∈ List.range (max (max q' s') 2 + 1) :=
    fun x hx => List.mem_range.mpr hx
  have hsym' : ∀ x : Nat, x ∈ List.range (max (max q' s') 2 + 1) →
      x ∈ (checkTransitionMachine q' s' p p').symbols := fun x hx => hx
  cases q with
  | zero =>
    by_cases hq : s = q'
    · simp [hq] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [checkTransitionMachine], hsym' _ (hsym q' (by omega))⟩
    · simp [hq] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [checkTransitionMachine], hsym' _ hs_mem⟩
  | succ q =>
    cases q with
    | zero =>
      by_cases hs : s = s'
      · simp [hs] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [checkTransitionMachine], hsym' _ (hsym s' (by omega))⟩
      · simp [hs] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [checkTransitionMachine], hsym' _ hs_mem⟩
    | succ q =>
      cases q with
      | zero =>
        by_cases hm : moveHead p (moveOfCode s) = p'
        · simp [hm] at htr
          rcases htr with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [checkTransitionMachine], hsym' _ hs_mem⟩
        · simp [hm] at htr
          rcases htr with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [checkTransitionMachine], hsym' _ hs_mem⟩
      | succ q =>
        cases q with
        | zero =>
          by_cases h0 : s = 0
          · simp [h0] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [checkTransitionMachine], hsym' _ (hsym 0 (by omega))⟩
          · simp [h0] at htr
            rcases htr with ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [checkTransitionMachine], hsym' _ hs_mem⟩
        | succ _ => simp at htr

theorem checkTransitionMachine_deterministic (q' s' p p' : Nat) :
    Deterministic (checkTransitionMachine q' s' p p') := by
  intro q s
  unfold checkTransitionMachine
  cases q with
  | zero => by_cases hq : s = q' <;> simp [hq]
  | succ q =>
    cases q with
    | zero => by_cases hs : s = s' <;> simp [hs]
    | succ q =>
      cases q with
      | zero => by_cases hm : moveHead p (moveOfCode s) = p' <;> simp [hm]
      | succ q =>
        cases q with
        | zero => by_cases h0 : s = 0 <;> simp [h0]
        | succ _ => simp

/-- Traza explicita del verificador sobre la entrada codificada. -/
def checkTransitionTrace (q' s' p p' : Nat) (mv : Move) (t : Nat) : Config :=
  match t with
  | 0 => (0, 0, [q', s', moveCode mv, 0])
  | 1 => (1, 1, [q', s', moveCode mv, 0])
  | 2 => (2, 2, [q', s', moveCode mv, 0])
  | 3 => (3, 3, [q', s', moveCode mv, 0])
  | _ => (4, 3, [q', s', moveCode mv, 0])

theorem checkTransition_acceptingTrace {q' s' p p' : Nat} {mv : Move}
    (h : moveHead p mv = p') :
    AcceptingTrace (checkTransitionMachine q' s' p p') [q', s', moveCode mv, 0] 4 := by
  refine ⟨checkTransitionTrace q' s' p p' mv, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro p0; rfl
  · intro t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · show Step (checkTransitionMachine q' s' p p') (0, 0, [q', s', moveCode mv, 0])
          (1, 1, [q', s', moveCode mv, 0])
      refine ⟨1, q', .Right, ?_, rfl, rfl, rfl⟩
      have htr : (checkTransitionMachine q' s' p p').trans 0 q' = [(1, q', Move.Right)] := by
        unfold checkTransitionMachine; simp
      show (1, q', Move.Right) ∈ (checkTransitionMachine q' s' p p').trans 0 q'
      rw [htr]; exact List.mem_singleton_self _
    · show Step (checkTransitionMachine q' s' p p') (1, 1, [q', s', moveCode mv, 0])
          (2, 2, [q', s', moveCode mv, 0])
      refine ⟨2, s', .Right, ?_, rfl, rfl, rfl⟩
      have htr : (checkTransitionMachine q' s' p p').trans 1 s' = [(2, s', Move.Right)] := by
        unfold checkTransitionMachine; simp
      show (2, s', Move.Right) ∈ (checkTransitionMachine q' s' p p').trans 1 s'
      rw [htr]; exact List.mem_singleton_self _
    · show Step (checkTransitionMachine q' s' p p') (2, 2, [q', s', moveCode mv, 0])
          (3, 3, [q', s', moveCode mv, 0])
      refine ⟨3, moveCode mv, .Right, ?_, rfl, rfl, rfl⟩
      have htr : (checkTransitionMachine q' s' p p').trans 2 (moveCode mv) =
          [(3, moveCode mv, Move.Right)] := by
        unfold checkTransitionMachine
        simp [h, moveOfCode_moveCode]
      show (3, moveCode mv, Move.Right) ∈ (checkTransitionMachine q' s' p p').trans 2 (moveCode mv)
      rw [htr]; exact List.mem_singleton_self _
    · show Step (checkTransitionMachine q' s' p p') (3, 3, [q', s', moveCode mv, 0])
          (4, 3, [q', s', moveCode mv, 0])
      refine ⟨4, 0, .Stay, ?_, rfl, rfl, rfl⟩
      have htr : (checkTransitionMachine q' s' p p').trans 3 0 = [(4, 0, Move.Stay)] := by
        unfold checkTransitionMachine; simp
      show (4, 0, Move.Stay) ∈ (checkTransitionMachine q' s' p p').trans 3 0
      rw [htr]; exact List.mem_singleton_self _
  · rfl

/-- Enlace con `hasTransitionB`: si una transicion de `M.trans q s`
    coincide con el objetivo, entonces `hasTransitionB` es `true`. -/
theorem hasTransitionB_of_mem {M : Machine} {q s q' s' p p' : Nat}
    {tr : Nat × Symbol × Move} (h : tr ∈ M.trans q s)
    (h1 : tr.1 = q') (h2 : tr.2.1 = s') (h3 : moveHead p tr.2.2 = p') :
    hasTransitionB M q s q' s' p p' = true := by
  unfold hasTransitionB
  rw [List.any_eq_true]
  exact ⟨tr, h, by simp [h1, h2, h3]⟩

/-- Reescribir el simbolo leido en su propia posicion no cambia
    ninguna lectura de la cinta. -/
theorem tapeAt_updateTape_tapeAt (l : List Symbol) (p q : Nat) :
    tapeAt (updateTape l p (tapeAt l p)) q = tapeAt l q := by
  induction l generalizing p q with
  | nil =>
    induction p generalizing q with
    | zero => cases q <;> rfl
    | succ p ih =>
      cases q with
      | zero => rfl
      | succ q => exact ih q
  | cons a as ih =>
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q => rfl
    | succ p =>
      cases q with
      | zero => rfl
      | succ q => exact ih p q

/-- El verificador siempre reescribe el simbolo que leyo. -/
theorem checkTransitionMachine_trans_snd {q' s' p p' : Nat} {q x : Nat}
    {tr : Nat × Symbol × Move} (h : tr ∈ (checkTransitionMachine q' s' p p').trans q x) :
    tr.2.1 = x := by
  unfold checkTransitionMachine at h
  cases q with
  | zero => by_cases hx : x = q' <;> simp [hx] at h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [hx]
  | succ q =>
    cases q with
    | zero => by_cases hx : x = s' <;> simp [hx] at h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [hx]
    | succ q =>
      cases q with
      | zero => by_cases hx : moveHead p (moveOfCode x) = p' <;> simp [hx] at h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [hx]
      | succ q =>
        cases q with
        | zero => by_cases hx : x = 0 <;> simp [hx] at h <;> rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [hx]
        | succ _ => simp at h

/-- Las transiciones de los estados de verificacion, explicitadas. -/
theorem checkTransitionMachine_trans_zero (q' s' p p' x : Nat) :
    (checkTransitionMachine q' s' p p').trans 0 x =
      if x = q' then [(1, x, .Right)] else [(5, x, .Stay)] := by
  unfold checkTransitionMachine; rfl

theorem checkTransitionMachine_trans_one (q' s' p p' x : Nat) :
    (checkTransitionMachine q' s' p p').trans 1 x =
      if x = s' then [(2, x, .Right)] else [(5, x, .Stay)] := by
  unfold checkTransitionMachine; rfl

theorem checkTransitionMachine_trans_two (q' s' p p' x : Nat) :
    (checkTransitionMachine q' s' p p').trans 2 x =
      if moveHead p (moveOfCode x) = p' then [(3, x, .Right)] else [(5, x, .Stay)] := by
  unfold checkTransitionMachine; rfl

theorem checkTransitionMachine_trans_three (q' s' p p' x : Nat) :
    (checkTransitionMachine q' s' p p').trans 3 x =
      if x = 0 then [(4, x, .Stay)] else [(5, x, .Stay)] := by
  unfold checkTransitionMachine; rfl

theorem checkTransitionMachine_trans_nil_of_ge {q' s' p p' x q : Nat}
    (h : 4 ≤ q) : (checkTransitionMachine q' s' p p').trans q x = [] := by
  cases q with
  | zero => omega
  | succ q => cases q with
    | zero => omega
    | succ q => cases q with
      | zero => omega
      | succ q => cases q with
        | zero => omega
        | succ _ => rfl

/-- Sonoridad del verificador: toda traza aceptante de longitud `4`
    fuerza las cuatro lecturas de la entrada codificada. -/
theorem checkTransition_sound {q' s' p p' : Nat} {input : List Symbol}
    (h : AcceptingTrace (checkTransitionMachine q' s' p p') input 4) :
    tapeAt input 0 = q' ∧ tapeAt input 1 = s' ∧
    moveHead p (moveOfCode (tapeAt input 2)) = p' ∧ tapeAt input 3 = 0 := by
  obtain ⟨trace, hstart, hhead, htape, hsteps, haccept⟩ := h
  have htape_inv : ∀ t, t ≤ 4 → ∀ r, tapeAt (trace t).2.2 r = tapeAt input r := by
    intro t
    induction t with
    | zero => intro _ r; exact htape r
    | succ t ih =>
      intro ht r
      obtain ⟨q₁, s₁, mv₁, hmem, _hstate, _hhead', htape'⟩ := hsteps t (by omega)
      have hsnd : s₁ = tapeAt (trace t).2.2 (trace t).2.1 :=
        checkTransitionMachine_trans_snd hmem
      rw [htape', hsnd, tapeAt_updateTape_tapeAt]
      exact ih (by omega) r
  have hstart0 : (trace 0).1 = 0 := hstart
  obtain ⟨q₁, s₁, mv₁, hmem0, hstate0, hhead0, _⟩ := hsteps 0 (by omega)
  rw [hstart0, hhead] at hmem0
  rw [checkTransitionMachine_trans_zero] at hmem0
  have htape0 : tapeAt (trace 0).2.2 0 = tapeAt input 0 := htape_inv 0 (by omega) 0
  rw [htape0] at hmem0
  have hread0 : tapeAt input 0 = q' := by
    by_cases h0 : tapeAt input 0 = q'
    · exact h0
    · simp [h0] at hmem0
      rcases hmem0 with ⟨rfl, rfl, rfl⟩
      obtain ⟨q₂, s₂, mv₂, hmem1, _, _, _⟩ := hsteps 1 (by omega)
      rw [hstate0, checkTransitionMachine_trans_nil_of_ge (by omega : 4 ≤ 5)] at hmem1
      simp at hmem1
  have hstate1 : (trace 1).1 = 1 := by
    simp [hread0] at hmem0
    rcases hmem0 with ⟨rfl, rfl, rfl⟩
    exact hstate0
  have hhead1 : (trace 1).2.1 = 1 := by
    simp [hread0] at hmem0
    rcases hmem0 with ⟨rfl, rfl, rfl⟩
    rw [hhead0, hhead]; rfl
  obtain ⟨q₂, s₂, mv₂, hmem1, hstate1', hhead1', _⟩ := hsteps 1 (by omega)
  rw [hstate1, hhead1] at hmem1
  rw [checkTransitionMachine_trans_one] at hmem1
  have htape1 : tapeAt (trace 1).2.2 1 = tapeAt input 1 := htape_inv 1 (by omega) 1
  rw [htape1] at hmem1
  have hread1 : tapeAt input 1 = s' := by
    by_cases h1 : tapeAt input 1 = s'
    · exact h1
    · simp [h1] at hmem1
      rcases hmem1 with ⟨rfl, rfl, rfl⟩
      obtain ⟨q₃, s₃, mv₃, hmem2, _, _, _⟩ := hsteps 2 (by omega)
      rw [hstate1', checkTransitionMachine_trans_nil_of_ge (by omega : 4 ≤ 5)] at hmem2
      simp at hmem2
  have hstate2 : (trace 2).1 = 2 := by
    simp [hread1] at hmem1
    rcases hmem1 with ⟨rfl, rfl, rfl⟩
    exact hstate1'
  have hhead2 : (trace 2).2.1 = 2 := by
    simp [hread1] at hmem1
    rcases hmem1 with ⟨rfl, rfl, rfl⟩
    rw [hhead1', hhead1]; rfl
  obtain ⟨q₃, s₃, mv₃, hmem2, hstate2', hhead2', _⟩ := hsteps 2 (by omega)
  rw [hstate2, hhead2] at hmem2
  rw [checkTransitionMachine_trans_two] at hmem2
  have htape2 : tapeAt (trace 2).2.2 2 = tapeAt input 2 := htape_inv 2 (by omega) 2
  rw [htape2] at hmem2
  have hread2 : moveHead p (moveOfCode (tapeAt input 2)) = p' := by
    by_cases h2 : moveHead p (moveOfCode (tapeAt input 2)) = p'
    · exact h2
    · simp [h2] at hmem2
      rcases hmem2 with ⟨rfl, rfl, rfl⟩
      obtain ⟨q₄, s₄, mv₄, hmem3, _, _, _⟩ := hsteps 3 (by omega)
      rw [hstate2', checkTransitionMachine_trans_nil_of_ge (by omega : 4 ≤ 5)] at hmem3
      simp at hmem3
  have hstate3 : (trace 3).1 = 3 := by
    simp [hread2] at hmem2
    rcases hmem2 with ⟨rfl, rfl, rfl⟩
    exact hstate2'
  have hhead3 : (trace 3).2.1 = 3 := by
    simp [hread2] at hmem2
    rcases hmem2 with ⟨rfl, rfl, rfl⟩
    rw [hhead2', hhead2]; rfl
  obtain ⟨q₄, s₄, mv₄, hmem3, hstate3', _hhead3', _⟩ := hsteps 3 (by omega)
  rw [hstate3, hhead3] at hmem3
  rw [checkTransitionMachine_trans_three] at hmem3
  have htape3 : tapeAt (trace 3).2.2 3 = tapeAt input 3 := htape_inv 3 (by omega) 3
  rw [htape3] at hmem3
  have hread3 : tapeAt input 3 = 0 := by
    by_cases h3 : tapeAt input 3 = 0
    · exact h3
    · simp [h3] at hmem3
      rcases hmem3 with ⟨rfl, rfl, rfl⟩
      rw [hstate3'] at haccept
      simp [checkTransitionMachine] at haccept
  exact ⟨hread0, hread1, hread2, hread3⟩

/-- Si dos cintas tienen las mismas lecturas, actualizar una
    posicion con el mismo simbolo conserva la igualdad. -/
theorem tapeAt_updateTape_of_tapeAt_eq {l1 l2 : List Symbol} {s : Nat}
    (h : ∀ r, tapeAt l1 r = tapeAt l2 r) (p r : Nat) :
    tapeAt (updateTape l1 p s) r = tapeAt (updateTape l2 p s) r := by
  induction p generalizing l1 l2 r with
  | zero =>
    cases l1 with
    | nil => cases l2 with
      | nil => cases r <;> rfl
      | cons b bs => cases r with
        | zero => rfl
        | succ r => show (0 : Nat) = tapeAt bs r; exact h (r + 1)
    | cons a as => cases l2 with
      | nil => cases r with
        | zero => rfl
        | succ r => show tapeAt as r = (0 : Nat); exact h (r + 1)
      | cons b bs => cases r with
        | zero => rfl
        | succ r => exact h (r + 1)
  | succ p ih =>
    cases l1 with
    | nil => cases l2 with
      | nil => cases r with
        | zero => rfl
        | succ r => rfl
      | cons b bs => cases r with
        | zero => exact h 0
        | succ r => exact ih (fun r => h (r + 1)) r
    | cons a as => cases l2 with
      | nil => cases r with
        | zero => exact h 0
        | succ r => exact ih (fun r => h (r + 1)) r
      | cons b bs => cases r with
        | zero => exact h 0
        | succ r => exact ih (fun r => h (r + 1)) r

/-- Composicion secuencial de maquinas. -/
def composeMachine (M1 M2 : Machine) : Machine where
  states := M1.states ++ (List.map (fun x => M1.states.length + x) M2.states)
  symbols := M1.symbols
  start := M1.start
  accept := M1.states.length + M2.accept
  trans := fun q s =>
    if q < M1.states.length then
      if q = M1.accept then [(M1.states.length + M2.start, s, .Stay)]
      else M1.trans q s
    else List.map (fun tr => (M1.states.length + tr.1, tr.2.1, tr.2.2))
      (M2.trans (q - M1.states.length) s)

theorem composeMachine_states_length (M1 M2 : Machine) :
    (composeMachine M1 M2).states.length = M1.states.length + M2.states.length := by
  simp [composeMachine]

theorem composeMachine_trans_of_lt {M1 M2 : Machine} {q s : Nat}
    (h : q < M1.states.length) :
    (composeMachine M1 M2).trans q s =
      if q = M1.accept then [(M1.states.length + M2.start, s, .Stay)]
      else M1.trans q s := by
  unfold composeMachine
  simp [h]

theorem composeMachine_trans_of_ge {M1 M2 : Machine} {q s : Nat}
    (h : M1.states.length ≤ q) :
    (composeMachine M1 M2).trans q s =
      List.map (fun tr => (M1.states.length + tr.1, tr.2.1, tr.2.2))
        (M2.trans (q - M1.states.length) s) := by
  unfold composeMachine
  simp [Nat.not_lt.mpr h]

theorem composeMachine_valid {M1 M2 : Machine} (h1 : M1.Valid) (h2 : M2.Valid)
    (hsym : M1.symbols = M2.symbols) : (composeMachine M1 M2).Valid := by
  have hn1 : M1.states = List.range M1.states.length := h1.2.2.2.1
  have hn2 : M2.states = List.range M2.states.length := h2.2.2.2.1
  refine ⟨?_, ?_, h1.2.2.1, ?_, h1.2.2.2.2.1, ?_⟩
  · show M1.start ∈ M1.states ++ List.map (fun x => M1.states.length + x) M2.states
    exact List.mem_append_left _ h1.1
  · show M1.states.length + M2.accept ∈
      M1.states ++ List.map (fun x => M1.states.length + x) M2.states
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨M2.accept, h2.2.1, rfl⟩
  · show (M1.states ++ List.map (fun x => M1.states.length + x) M2.states) =
        List.range (M1.states ++ List.map (fun x => M1.states.length + x) M2.states).length
    rw [List.length_append, List.length_map, hn1, hn2]
    simp only [List.length_range]
    exact List.range_add.symm
  · intro q s hq hs tr htr
    by_cases hlt : q < M1.states.length
    · rw [composeMachine_trans_of_lt hlt] at htr
      by_cases hacc : q = M1.accept
      · simp [hacc] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        have hstate : M1.states.length + M2.start ∈
            M1.states ++ List.map (fun x => M1.states.length + x) M2.states :=
          List.mem_append_right _ (List.mem_map.mpr ⟨M2.start, h2.1, rfl⟩)
        exact ⟨hstate, hs⟩
      · simp [hacc] at htr
        have hq' : q ∈ M1.states := by
          rw [hn1]; exact List.mem_range.mpr hlt
        obtain ⟨hstate, hsymb⟩ := h1.2.2.2.2.2 q s hq' hs tr htr
        exact ⟨List.mem_append_left _ hstate, hsymb⟩
    · rw [composeMachine_trans_of_ge (Nat.le_of_not_lt hlt)] at htr
      obtain ⟨tr0, htr0, rfl⟩ := List.mem_map.mp htr
      have hq' : q - M1.states.length ∈ M2.states := by
        rw [hn2]
        apply List.mem_range.mpr
        have hlen : q ∈ M1.states ++ List.map (fun x => M1.states.length + x) M2.states := hq
        rw [List.mem_append] at hlen
        rcases hlen with hleft | hright
        · rw [hn1, List.mem_range] at hleft; omega
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hright
          rw [hn2, List.mem_range] at hx; omega
      have hs' : s ∈ M2.symbols := by rw [← hsym]; exact hs
      obtain ⟨hstate, hsymb⟩ := h2.2.2.2.2.2 (q - M1.states.length) s hq' hs' tr0 htr0
      refine ⟨?_, ?_⟩
      · show M1.states.length + tr0.1 ∈ M1.states ++ List.map (fun x => M1.states.length + x) M2.states
        exact List.mem_append_right _ (List.mem_map.mpr ⟨tr0.1, hstate, rfl⟩)
      · show tr0.2.1 ∈ M1.symbols
        rw [hsym]; exact hsymb

theorem composeMachine_deterministic {M1 M2 : Machine}
    (h1 : Deterministic M1) (h2 : Deterministic M2) :
    Deterministic (composeMachine M1 M2) := by
  intro q s
  by_cases hlt : q < M1.states.length
  · rw [composeMachine_trans_of_lt hlt]
    by_cases hacc : q = M1.accept
    · simp [hacc]
    · simp [hacc]; exact h1 q s
  · rw [composeMachine_trans_of_ge (Nat.le_of_not_lt hlt), List.length_map]
    exact h2 (q - M1.states.length) s

/-- Traza compuesta: `trace1` hasta `T1`, un paso de handoff al
    inicio de `M2` (misma cinta que la de `trace2 0`), y `trace2`
    desplazado. -/
def composeTrace (M1 M2 : Machine) (trace1 trace2 : Nat → Config)
    (T1 : Nat) (t : Nat) : Config :=
  if t ≤ T1 then trace1 t
  else if t = T1 + 1 then
    (M1.states.length + M2.start, (trace1 T1).2.1, (trace2 0).2.2)
  else (M1.states.length + (trace2 (t - T1 - 1)).1,
    (trace2 (t - T1 - 1)).2.1, (trace2 (t - T1 - 1)).2.2)

theorem composeTrace_eq_of_le {M1 M2 : Machine} {trace1 trace2 : Nat → Config}
    {T1 t : Nat} (h : t ≤ T1) :
    composeTrace M1 M2 trace1 trace2 T1 t = trace1 t := by
  simp [composeTrace, h]

theorem composeTrace_eq_handoff {M1 M2 : Machine} {trace1 trace2 : Nat → Config}
    {T1 : Nat} :
    composeTrace M1 M2 trace1 trace2 T1 (T1 + 1) =
      (M1.states.length + M2.start, (trace1 T1).2.1, (trace2 0).2.2) := by
  simp [composeTrace, Nat.not_le.mpr (Nat.lt_succ_self T1)]

theorem composeTrace_eq_of_gt {M1 M2 : Machine} {trace1 trace2 : Nat → Config}
    {T1 t : Nat} (h : T1 + 1 < t) :
    composeTrace M1 M2 trace1 trace2 T1 t =
      (M1.states.length + (trace2 (t - T1 - 1)).1,
        (trace2 (t - T1 - 1)).2.1, (trace2 (t - T1 - 1)).2.2) := by
  simp [composeTrace, Nat.not_le.mpr (show T1 < t by omega), Nat.ne_of_gt h]

/-- Composicion de trazas aceptantes. -/
theorem composeTrace_steps {M1 M2 : Machine} {trace1 trace2 : Nat → Config}
    {T1 T2 : Nat}
    (h1valid : M1.Valid)
    (h1steps : ∀ t, t < T1 → Step M1 (trace1 t) (trace1 (t + 1)))
    (h1accept : (trace1 T1).1 = M1.accept)
    (h1noearly : ∀ t, t < T1 → (trace1 t).1 ≠ M1.accept)
    (h1state : ∀ t, t ≤ T1 → (trace1 t).1 < M1.states.length)
    (h2start : (trace2 0).1 = M2.start) (h2head : (trace2 0).2.1 = (trace1 T1).2.1)
    (h2tape : (trace2 0).2.2 =
      updateTape (trace1 T1).2.2 (trace1 T1).2.1 (tapeAt (trace1 T1).2.2 (trace1 T1).2.1))
    (h2steps : ∀ t, t < T2 → Step M2 (trace2 t) (trace2 (t + 1))) :
    ∀ t, t < T1 + 1 + T2 → Step (composeMachine M1 M2)
      (composeTrace M1 M2 trace1 trace2 T1 t)
      (composeTrace M1 M2 trace1 trace2 T1 (t + 1)) := by
  have hn1 : M1.states = List.range M1.states.length := h1valid.2.2.2.1
  have hacc_lt : M1.accept < M1.states.length :=
    List.mem_range.mp (hn1 ▸ h1valid.2.1)
  have stepM2 : ∀ u, u < T2 →
      Step (composeMachine M1 M2)
        (composeTrace M1 M2 trace1 trace2 T1 (T1 + 1 + u))
        (composeTrace M1 M2 trace1 trace2 T1 (T1 + 1 + (u + 1))) := by
    intro u hu
    obtain ⟨q₁, s₁, mv₁, hmem, hstate, hhead', htape'⟩ := h2steps u hu
    have hsrc : composeTrace M1 M2 trace1 trace2 T1 (T1 + 1 + u) =
        (M1.states.length + (trace2 u).1, (trace2 u).2.1, (trace2 u).2.2) := by
      cases u with
      | zero =>
        rw [composeTrace_eq_handoff]
        simp [h2start, h2head]
      | succ u =>
        rw [composeTrace_eq_of_gt (by omega)]
        rw [show T1 + 1 + (u + 1) - T1 - 1 = u + 1 from by omega]
    have hdst : composeTrace M1 M2 trace1 trace2 T1 (T1 + 1 + (u + 1)) =
        (M1.states.length + (trace2 (u + 1)).1, (trace2 (u + 1)).2.1,
          (trace2 (u + 1)).2.2) := by
      rw [composeTrace_eq_of_gt (show T1 + 1 < T1 + 1 + (u + 1) from by omega)]
      rw [show T1 + 1 + (u + 1) - T1 - 1 = u + 1 from by omega]
    rw [hsrc, hdst]
    refine ⟨M1.states.length + q₁, s₁, mv₁, ?_, ?_, ?_, ?_⟩
    · have hge : M1.states.length ≤ M1.states.length + (trace2 u).1 := by omega
      rw [composeMachine_trans_of_ge hge, Nat.add_sub_cancel_left]
      exact List.mem_map.mpr ⟨(q₁, s₁, mv₁), hmem, rfl⟩
    · rw [hstate]
    · rw [hhead']
    · rw [htape']
  intro t ht
  rcases Nat.lt_or_ge t T1 with hlt | hge
  · rw [composeTrace_eq_of_le (Nat.le_of_lt hlt),
      composeTrace_eq_of_le (by omega : t + 1 ≤ T1)]
    obtain ⟨q₁, s₁, mv₁, hmem, hstate, hhead', htape'⟩ := h1steps t hlt
    refine ⟨q₁, s₁, mv₁, ?_, hstate, hhead', htape'⟩
    rw [composeMachine_trans_of_lt (h1state t (Nat.le_of_lt hlt))]
    rw [if_neg (h1noearly t hlt)]
    exact hmem
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [composeTrace_eq_of_le (Nat.le_refl _), composeTrace_eq_handoff]
      refine ⟨M1.states.length + M2.start,
        tapeAt (trace1 T1).2.2 (trace1 T1).2.1, .Stay, ?_, rfl, rfl, ?_⟩
      · rw [h1accept, composeMachine_trans_of_lt hacc_lt, if_pos rfl]
        exact List.mem_singleton_self _
      · exact h2tape
    · have hstep := stepM2 (t - T1 - 1) (by omega)
      have e1 : T1 + 1 + (t - T1 - 1) = t := by omega
      have e2 : T1 + 1 + (t - T1 - 1 + 1) = t + 1 := by omega
      rw [e1, e2] at hstep
      exact hstep

theorem composeMachine_acceptingTrace {M1 M2 : Machine} {input : List Symbol}
    {trace1 trace2 : Nat → Config} {T1 T2 : Nat}
    (h1valid : M1.Valid) (h2valid : M2.Valid)
    (h1start : (trace1 0).1 = M1.start) (h1head : (trace1 0).2.1 = 0)
    (h1tape : ∀ p, tapeAt (trace1 0).2.2 p = tapeAt input p)
    (h1steps : ∀ t, t < T1 → Step M1 (trace1 t) (trace1 (t + 1)))
    (h1accept : (trace1 T1).1 = M1.accept)
    (h1noearly : ∀ t, t < T1 → (trace1 t).1 ≠ M1.accept)
    (h1state : ∀ t, t ≤ T1 → (trace1 t).1 < M1.states.length)
    (h2start : (trace2 0).1 = M2.start) (h2head : (trace2 0).2.1 = (trace1 T1).2.1)
    (h2tape : (trace2 0).2.2 =
      updateTape (trace1 T1).2.2 (trace1 T1).2.1 (tapeAt (trace1 T1).2.2 (trace1 T1).2.1))
    (h2steps : ∀ t, t < T2 → Step M2 (trace2 t) (trace2 (t + 1)))
    (h2state : ∀ t, t ≤ T2 → (trace2 t).1 < M2.states.length)
    (h2accept : (trace2 T2).1 = M2.accept) :
    AcceptingTrace (composeMachine M1 M2) input (T1 + 1 + T2) := by
  refine ⟨composeTrace M1 M2 trace1 trace2 T1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [composeTrace_eq_of_le (Nat.zero_le _)]; exact h1start
  · rw [composeTrace_eq_of_le (Nat.zero_le _)]; exact h1head
  · rw [composeTrace_eq_of_le (Nat.zero_le _)]; exact h1tape
  · exact composeTrace_steps h1valid h1steps h1accept h1noearly h1state h2start h2head h2tape h2steps
  · cases T2 with
    | zero =>
      rw [composeTrace_eq_handoff]
      have : M2.start = M2.accept := by rw [← h2accept]; exact h2start.symm
      rw [this]
      rfl
    | succ T2 =>
      rw [composeTrace_eq_of_gt (by omega : T1 + 1 < T1 + 1 + (T2 + 1))]
      show M1.states.length + (trace2 (T1 + 1 + (T2 + 1) - T1 - 1)).1 =
        M1.states.length + M2.accept
      rw [show T1 + 1 + (T2 + 1) - T1 - 1 = T2 + 1 from by omega, h2accept]

theorem incrementThenAppend_acceptingTrace {L c : Nat} (hL : 2 ≤ L) (hc : c < L) (k : Nat) :
    AcceptingTrace (composeMachine (incrementReturnMachine 3) (appendMachine L c))
      (List.replicate k 1) ((2 * k + 2) + 1 + ((k + 1) + 1)) := by
  refine composeMachine_acceptingTrace (trace1 := incrementReturnTrace k)
    (trace2 := appendTrace (List.replicate (k + 1) 1) c)
    (incrementReturnMachine_valid (by omega)) (appendMachine_valid (by omega) hc)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [incrementReturnTrace, incrementReturnMachine]
  · simp [incrementReturnTrace, incrementReturnMachine]
  · rw [incrementReturnTrace_eq_of_le (Nat.zero_le _)]
    simp [List.replicate_zero, Nat.sub_zero]
  · intro t ht
    rcases Nat.lt_or_ge t k with hlt | hge
    · exact incrementReturn_step_mark hlt
    · rcases Nat.lt_or_ge t (2 * k + 1) with hlt2 | hge2
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · exact incrementReturn_step_increment k
        · exact incrementReturn_step_unmark hgt hlt2
      · have : t = 2 * k + 1 := by omega
        rw [this]
        exact incrementReturn_step_accept k
  · rw [incrementReturnTrace_eq_of_gt (by omega)]; rfl
  · intro t ht
    rcases Nat.lt_or_ge t k with hlt | hge
    · rw [incrementReturnTrace_eq_of_le (Nat.le_of_lt hlt)]; show (0 : Nat) ≠ 2; omega
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · rw [incrementReturnTrace_eq_of_le (Nat.le_refl _)]; show (0 : Nat) ≠ 2; omega
      · rw [incrementReturnTrace_eq_of_mid hgt (by omega)]; show (1 : Nat) ≠ 2; omega
  · intro t ht
    rcases Nat.lt_or_ge t k with hlt | hge
    · rw [incrementReturnTrace_eq_of_le (Nat.le_of_lt hlt)];
      show (0 : Nat) < (incrementReturnMachine 3).states.length; simp [incrementReturnMachine]
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · rw [incrementReturnTrace_eq_of_le (Nat.le_refl _)];
        show (0 : Nat) < (incrementReturnMachine 3).states.length; simp [incrementReturnMachine]
      · rcases Nat.lt_or_ge t (2 * k + 1) with hlt2 | hge2
        · rw [incrementReturnTrace_eq_of_mid hgt (Nat.le_of_lt hlt2)];
          show (1 : Nat) < (incrementReturnMachine 3).states.length; simp [incrementReturnMachine]
        · rcases Nat.eq_or_lt_of_le hge2 with rfl | hlt3
          · rw [incrementReturnTrace_eq_of_mid hgt (Nat.le_refl _)];
            show (1 : Nat) < (incrementReturnMachine 3).states.length; simp [incrementReturnMachine]
          · have : t = 2 * k + 2 := by omega
            rw [this, incrementReturnTrace_eq_of_gt (by omega)];
            show (2 : Nat) < (incrementReturnMachine 3).states.length; simp [incrementReturnMachine]
  · rw [appendTrace_eq_of_le (Nat.zero_le _)]; rfl
  · rw [appendTrace_eq_of_le (Nat.zero_le _), incrementReturnTrace_eq_of_gt (by omega)]
  · rw [incrementReturnTrace_eq_of_gt (by omega), appendTrace_eq_of_le (Nat.zero_le _)]
    exact (updateTape_tapeAt (by simp [List.length_replicate])).symm
  · intro t ht
    rcases Nat.lt_or_ge t (k + 1) with hlt | hge
    · refine append_step_of_lt (input := List.replicate (k + 1) 1) (L := L) (c := c) ?_ ?_
      · intro s hs
        rw [List.mem_replicate] at hs
        obtain ⟨_, rfl⟩ := hs
        constructor
        · exact Nat.zero_lt_succ _
        · exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hL
      · rw [List.length_replicate]; exact hlt
    · have : t = k + 1 := by omega
      rw [this]
      convert append_step_length using 2 <;> simp [List.length_replicate]
  · intro t ht
    rcases Nat.lt_or_ge t (k + 1) with hlt | hge
    · rw [appendTrace_eq_of_le (by rw [List.length_replicate]; exact Nat.le_of_lt hlt)];
      show (0 : Nat) < (appendMachine L c).states.length; simp [appendMachine]
    · rcases Nat.eq_or_lt_of_le hge with rfl | hlt3
      · have h := appendTrace_eq_of_le (input := List.replicate (k + 1) 1) (c := c)
          (t := k + 1) (by rw [List.length_replicate])
        rw [h]
        show (0 : Nat) < (appendMachine L c).states.length; simp [appendMachine]
      · have : t = (k + 1) + 1 := by omega
        have h := appendTrace_eq_of_lt (input := List.replicate (k + 1) 1) (c := c)
          (t := (k + 1) + 1) (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
        rw [this, h]
        show (1 : Nat) < (appendMachine L c).states.length; simp [appendMachine]
  · have h := appendTrace_eq_of_lt (input := List.replicate (k + 1) 1) (c := c)
      (t := (k + 1) + 1) (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
    rw [h]; rfl

/-- La configuracion final de la composicion: la cinta es el
    contador incrementado mas el simbolo `c` anadido, y el estado
    es el de aceptacion de `appendMachine` desplazado. -/
theorem incrementThenAppend_final_config {L c : Nat} (k : Nat) :
    composeTrace (incrementReturnMachine 3) (appendMachine L c)
        (incrementReturnTrace k) (appendTrace (List.replicate (k + 1) 1) c) (2 * k + 2)
        ((2 * k + 2) + 1 + ((k + 1) + 1)) =
      (4, k + 1, List.replicate (k + 1) 1 ++ [c]) := by
  rw [composeTrace_eq_of_gt (by omega)]
  rw [show (2 * k + 2) + 1 + ((k + 1) + 1) - (2 * k + 2) - 1 = (k + 1) + 1 from by omega,
    appendTrace_eq_of_lt (by rw [List.length_replicate]; exact Nat.lt_succ_self _),
    List.length_replicate, updateTape_replicate_succ_length]
  rfl

/-- Variante de `appendTrace` que parte de un cabezal `h0` (necesario
    para encadenar anexados con `composeMachine`). -/
def appendTraceFrom (input : List Symbol) (c : Nat) (h0 : Nat) (t : Nat) : Config :=
  if h0 + t ≤ input.length then (0, h0 + t, input)
  else (1, input.length, updateTape input input.length c)

theorem appendTraceFrom_eq_of_le {input : List Symbol} {c h0 t : Nat}
    (h : h0 + t ≤ input.length) :
    appendTraceFrom input c h0 t = (0, h0 + t, input) := by simp [appendTraceFrom, h]

theorem appendTraceFrom_eq_of_lt {input : List Symbol} {c h0 t : Nat}
    (h : input.length < h0 + t) :
    appendTraceFrom input c h0 t = (1, input.length, updateTape input input.length c) := by
  simp [appendTraceFrom, Nat.not_le.mpr h]

theorem appendFrom_step_of_lt {input : List Symbol} {L c h0 t : Nat}
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) (h : h0 + t < input.length) :
    Step (appendMachine L c) (appendTraceFrom input c h0 t)
      (appendTraceFrom input c h0 (t + 1)) := by
  rw [appendTraceFrom_eq_of_le (Nat.le_of_lt h), appendTraceFrom_eq_of_le (by omega)]
  have hmem : tapeAt input (h0 + t) ∈ input := tapeAt_mem h
  have hlt : 0 < tapeAt input (h0 + t) ∧ tapeAt input (h0 + t) < L := hin _ hmem
  refine ⟨0, tapeAt input (h0 + t), .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (appendMachine L c).trans 0 (tapeAt input (h0 + t)) =
        [(0, tapeAt input (h0 + t), Move.Right)] := by
      unfold appendMachine
      simp [hlt.1.ne', hlt.2]
    rw [htrans]
    exact List.mem_singleton_self _
  · show input = updateTape input (h0 + t) (tapeAt input (h0 + t))
    exact (updateTape_tapeAt h).symm

theorem appendFrom_step_length {input : List Symbol} {L c h0 : Nat} (h0le : h0 ≤ input.length) :
    Step (appendMachine L c) (appendTraceFrom input c h0 (input.length - h0))
      (appendTraceFrom input c h0 (input.length - h0 + 1)) := by
  have hle : h0 + (input.length - h0) = input.length := by omega
  have hlt : input.length < h0 + (input.length - h0 + 1) := by omega
  rw [show appendTraceFrom input c h0 (input.length - h0) =
      (0, input.length, input) by rw [appendTraceFrom_eq_of_le (by omega), hle],
    appendTraceFrom_eq_of_lt hlt]
  refine ⟨1, c, .Stay, ?_, rfl, rfl, rfl⟩
  have htrans : (appendMachine L c).trans 0 (tapeAt input input.length) =
      [(1, c, Move.Stay)] := by
    unfold appendMachine
    rw [tapeAt_length]
    simp
  rw [htrans]
  exact List.mem_singleton_self _

/-- `appendMachine` acepta desde cualquier cabezal `h0 ≤ input.length`,
    en `input.length - h0 + 1` pasos: componentes de la traza
    (sin exigir cabezal inicial `0`, como hace `AcceptingTrace`). -/
theorem appendFrom_trace_components {input : List Symbol} {L c h0 : Nat}
    (h0le : h0 ≤ input.length)
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) :
    (appendTraceFrom input c h0 0).1 = (appendMachine L c).start ∧
    (appendTraceFrom input c h0 0).2.1 = h0 ∧
    (∀ p, tapeAt (appendTraceFrom input c h0 0).2.2 p = tapeAt input p) ∧
    (∀ t, t < input.length - h0 + 1 →
      Step (appendMachine L c) (appendTraceFrom input c h0 t)
        (appendTraceFrom input c h0 (t + 1))) ∧
    (appendTraceFrom input c h0 (input.length - h0 + 1)).1 =
      (appendMachine L c).accept := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [appendTraceFrom_eq_of_le (by omega)]; rfl
  · rw [appendTraceFrom_eq_of_le (by omega)]; simp
  · rw [appendTraceFrom_eq_of_le (by omega)]
    intro p; rfl
  · intro t ht
    rcases Nat.lt_or_ge (h0 + t) input.length with hlt | hge
    · exact appendFrom_step_of_lt hin hlt
    · have : t = input.length - h0 := by omega
      rw [this]
      exact appendFrom_step_length h0le
  · rw [appendTraceFrom_eq_of_lt (by omega)]; rfl

/-- Leer una posicion interior de una lista de copias. -/
theorem tapeAt_replicate_of_lt {m a t : Nat} (h : t < m) :
    tapeAt (List.replicate m a) t = a := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih (Nat.lt_of_succ_lt_succ h)

/-- Primer doblado de primitivos: anexar dos veces. La traza
    compuesta acepta sobre `List.replicate n 1` en `2 * n + 3`
    pasos. -/
theorem appendTwice_acceptingTrace (n : Nat) :
    AcceptingTrace (composeMachine (appendMachine 2 1) (appendMachine 2 1))
      (List.replicate n 1) ((n + 1) + 1 + ((n + 1) - n + 1)) := by
  have hin : ∀ s ∈ List.replicate n 1, 0 < s ∧ s < 2 := by
    intro s hs
    rw [List.mem_replicate] at hs
    obtain ⟨_, rfl⟩ := hs
    exact ⟨by omega, by omega⟩
  refine composeMachine_acceptingTrace (trace1 := appendTrace (List.replicate n 1) 1)
    (trace2 := appendTraceFrom (List.replicate (n + 1) 1) 1 n)
    (input := List.replicate n 1) (T1 := n + 1) (T2 := (n + 1) - n + 1)
    (appendMachine_valid (L := 2) (c := 1) (by omega) (by omega)) (appendMachine_valid (L := 2) (c := 1) (by omega) (by omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [appendTrace_eq_of_le (Nat.zero_le _)]; rfl
  · rw [appendTrace_eq_of_le (Nat.zero_le _)]
  · rw [appendTrace_eq_of_le (Nat.zero_le _)]; intro p; rfl
  · intro t ht
    rcases Nat.lt_or_ge t n with hlt | hge
    · exact append_step_of_lt (input := List.replicate n 1) (L := 2) (c := 1) hin
        (by rw [List.length_replicate]; exact hlt)
    · have : t = n := by omega
      rw [this]
      have h := append_step_length (input := List.replicate n 1) (L := 2) (c := 1)
      rw [List.length_replicate] at h
      exact h
  · have h := appendTrace_eq_of_lt (input := List.replicate n 1) (c := 1) (t := n + 1)
      (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
    rw [h, List.length_replicate]; rfl
  · intro t ht
    rw [appendTrace_eq_of_le (by rw [List.length_replicate]; omega)];
    show (0 : Nat) ≠ 1; omega
  · intro t ht
    rcases Nat.lt_or_ge t n with hlt | hge
    · rw [appendTrace_eq_of_le (by rw [List.length_replicate]; exact Nat.le_of_lt hlt)];
      show (0 : Nat) < (appendMachine 2 1).states.length; simp [appendMachine]
    · rcases Nat.eq_or_lt_of_le hge with rfl | hlt3
      · rw [appendTrace_eq_of_le (by rw [List.length_replicate])];
        show (0 : Nat) < (appendMachine 2 1).states.length; simp [appendMachine]
      · have : t = n + 1 := by omega
        have h := appendTrace_eq_of_lt (input := List.replicate n 1) (c := 1) (t := n + 1)
          (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
        rw [this, h, List.length_replicate]
        show (1 : Nat) < (appendMachine 2 1).states.length; simp [appendMachine]
  · rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega)]; rfl
  · have h := appendTrace_eq_of_lt (input := List.replicate n 1) (c := 1) (t := n + 1)
      (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
    rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega), h, List.length_replicate]; rfl
  · have h := appendTrace_eq_of_lt (input := List.replicate n 1) (c := 1) (t := n + 1)
      (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
    rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega), h, List.length_replicate,
      updateTape_replicate_length]
    show List.replicate (n + 1) 1 =
      updateTape (List.replicate (n + 1) 1) n (tapeAt (List.replicate (n + 1) 1) n)
    exact (updateTape_tapeAt (by rw [List.length_replicate]; exact Nat.lt_succ_self _)).symm
  · intro t ht
    rcases Nat.lt_or_ge (n + t) (n + 1) with hlt | hge
    · have hin2 : ∀ s ∈ List.replicate (n + 1) 1, 0 < s ∧ s < 2 := by
        intro s hs
        rw [List.mem_replicate] at hs
        obtain ⟨_, rfl⟩ := hs
        constructor
        · exact Nat.zero_lt_succ _
        · exact Nat.lt_succ_self _
      exact appendFrom_step_of_lt (input := List.replicate (n + 1) 1) (L := 2) (c := 1) hin2
        (by rw [List.length_replicate]; exact hlt)
    · have : t = (n + 1) - n := by omega
      rw [this]
      have h := appendFrom_step_length (input := List.replicate (n + 1) 1) (L := 2) (c := 1)
        (h0 := n) (by rw [List.length_replicate]; omega)
      rw [List.length_replicate] at h
      exact h
  · intro t ht
    rcases Nat.lt_or_ge (n + t) (n + 1) with hlt | hge
    · rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; exact Nat.le_of_lt hlt)];
      show (0 : Nat) < (appendMachine 2 1).states.length; simp [appendMachine]
    · rcases Nat.eq_or_lt_of_le ht with rfl | hlt2
      · have h := appendTraceFrom_eq_of_lt (input := List.replicate (n + 1) 1) (c := 1) (h0 := n)
          (t := (n + 1) - n + 1) (by rw [List.length_replicate]; omega)
        rw [h]
        show (1 : Nat) < (appendMachine 2 1).states.length; simp [appendMachine]
      · have h1 : t = 1 := by omega
        rw [h1, appendTraceFrom_eq_of_le (by rw [List.length_replicate])]
        show (0 : Nat) < (appendMachine 2 1).states.length; simp [appendMachine]
  · have h := appendTraceFrom_eq_of_lt (input := List.replicate (n + 1) 1) (c := 1) (h0 := n)
      (t := (n + 1) - n + 1) (by rw [List.length_replicate]; omega)
    rw [h]; rfl

/-- Maquina identidad: acepta de inmediato sin tocar la cinta. -/
def identityMachine (L : Nat) : Machine where
  states := List.range 1
  symbols := List.range L
  start := 0
  accept := 0
  trans := fun _ _ => []

theorem identityMachine_valid {L : Nat} (hL : 1 ≤ L) : (identityMachine L).Valid := by
  refine ⟨by simp [identityMachine], by simp [identityMachine],
    List.mem_range.mpr (by omega), by simp [identityMachine],
    by simp [identityMachine], ?_⟩
  intro q s _ _ tr htr
  simp [identityMachine] at htr

theorem identityMachine_deterministic (L : Nat) : Deterministic (identityMachine L) := by
  intro q s; simp [identityMachine]

/-- Anexar `c` veces: identidad si `c = 0`; si no, la composicion
    de `appendManyMachine c` con un `appendMachine`. -/
def appendManyMachine : Nat → Machine
  | 0 => identityMachine 2
  | c + 1 => composeMachine (appendManyMachine c) (appendMachine 2 1)

theorem appendManyMachine_symbols (c : Nat) : (appendManyMachine c).symbols = List.range 2 := by
  induction c with
  | zero => rfl
  | succ c ih => show (appendManyMachine c).symbols = List.range 2; exact ih

theorem appendManyMachine_valid (c : Nat) : (appendManyMachine c).Valid := by
  induction c with
  | zero => exact identityMachine_valid (by omega)
  | succ c ih =>
    exact composeMachine_valid ih (appendMachine_valid (by omega) (by omega))
      (by rw [appendManyMachine_symbols]; rfl)

theorem appendManyMachine_deterministic (c : Nat) :
    Deterministic (appendManyMachine c) := by
  induction c with
  | zero => exact identityMachine_deterministic 2
  | succ c ih =>
    exact composeMachine_deterministic ih (appendMachine_deterministic 2 1)

/-- Numero de pasos de `appendManyMachine c` sobre un contador de
    `n` unos. -/
def appendManySteps (c n : Nat) : Nat :=
  if c = 0 then 0 else n + 3 * c - 1

/-- Cabezal final de `appendManyMachine c` sobre un contador de
    `n` unos. -/
def appendManyFinalHead (c n : Nat) : Nat :=
  if c = 0 then 0 else n + c - 1

/-- Traza recursiva de `appendManyMachine`: `appendManyTrace c n`
    para `c = 0` es constante; para `c + 1` es la composicion de
    la traza de `c` con el anexado siguiente. -/
def appendManyTrace : Nat → Nat → Nat → Config
  | 0, n, _ => (0, 0, List.replicate n 1)
  | c + 1, n, t =>
      composeTrace (appendManyMachine c) (appendMachine 2 1)
        (appendManyTrace c n) (appendTraceFrom (List.replicate (n + c) 1) 1 (appendManyFinalHead c n))
        (appendManySteps c n) t

theorem appendManySteps_zero (n : Nat) : appendManySteps 0 n = 0 := rfl

theorem appendManySteps_succ (c n : Nat) :
    appendManySteps (c + 1) n = appendManySteps c n + 1 + ((n + c) - appendManyFinalHead c n + 1) := by
  unfold appendManySteps appendManyFinalHead
  by_cases hc : c = 0
  · subst hc; show n + 3 * 1 - 1 = 0 + 1 + ((n + 0 - 0) + 1); omega
  · rw [if_neg hc, if_neg hc, if_neg (by omega : c + 1 ≠ 0)]
    omega

theorem appendManyTrace_zero (n t : Nat) :
    appendManyTrace 0 n t = (0, 0, List.replicate n 1) := rfl

theorem appendManyTrace_succ (c n t : Nat) :
    appendManyTrace (c + 1) n t =
      composeTrace (appendManyMachine c) (appendMachine 2 1)
        (appendManyTrace c n) (appendTraceFrom (List.replicate (n + c) 1) 1 (appendManyFinalHead c n))
        (appendManySteps c n) t := rfl

theorem appendManyFinalHead_le (c n : Nat) : appendManyFinalHead c n ≤ n + c := by
  unfold appendManyFinalHead
  by_cases hc : c = 0
  · subst hc; show (0 : Nat) ≤ n + 0; omega
  · rw [if_neg hc]; omega

theorem appendManyFinalHead_lt {n : Nat} (hn : 1 ≤ n) (c : Nat) :
    appendManyFinalHead c n < n + c := by
  unfold appendManyFinalHead
  by_cases hc : c = 0
  · subst hc; show (0 : Nat) < n + 0; omega
  · rw [if_neg hc]; omega

theorem List.replicate_append_singleton (m a : Nat) :
    List.replicate m a ++ [a] = List.replicate (m + 1) a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    rfl

/-- Componentes de la traza de `appendManyMachine c` sobre un
    contador unario de `n` unos, por induccion sobre `c`. -/
theorem appendMany_trace_components (c n : Nat) (hn : 1 ≤ n) :
    (appendManyTrace c n 0).1 = (appendManyMachine c).start ∧
    (appendManyTrace c n 0).2.1 = 0 ∧
    (∀ p, tapeAt (appendManyTrace c n 0).2.2 p = tapeAt (List.replicate n 1) p) ∧
    (∀ t, t < appendManySteps c n →
      Step (appendManyMachine c) (appendManyTrace c n t) (appendManyTrace c n (t + 1))) ∧
    (appendManyTrace c n (appendManySteps c n)).1 = (appendManyMachine c).accept ∧
    (appendManyTrace c n (appendManySteps c n)).2.1 = appendManyFinalHead c n ∧
    (appendManyTrace c n (appendManySteps c n)).2.2 = List.replicate (n + c) 1 ∧
    (∀ t, t < appendManySteps c n → (appendManyTrace c n t).1 ≠ (appendManyMachine c).accept) ∧
    (∀ t, t ≤ appendManySteps c n → (appendManyTrace c n t).1 < (appendManyMachine c).states.length) := by
  induction c with
  | zero =>
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · intro p; rfl
    · intro t ht; rw [appendManySteps_zero] at ht; omega
    · intro t ht; rw [appendManySteps_zero] at ht; omega
    · intro t ht; show (0 : Nat) < (identityMachine 2).states.length; simp [identityMachine]
  | succ c ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9⟩ := ih
    have hfhle : appendManyFinalHead c n ≤ n + c := appendManyFinalHead_le c n
    have hfhlt : appendManyFinalHead c n < n + c := appendManyFinalHead_lt hn c
    have hsteps : ∀ t, t < appendManySteps c n + 1 + ((n + c) - appendManyFinalHead c n + 1) →
        Step (appendManyMachine (c + 1))
          (appendManyTrace (c + 1) n t) (appendManyTrace (c + 1) n (t + 1)) := by
      intro t ht
      rw [appendManyTrace_succ, appendManyTrace_succ]
      show Step (composeMachine (appendManyMachine c) (appendMachine 2 1))
        (composeTrace (appendManyMachine c) (appendMachine 2 1) (appendManyTrace c n)
          (appendTraceFrom (List.replicate (n + c) 1) 1 (appendManyFinalHead c n)) (appendManySteps c n) t)
        (composeTrace (appendManyMachine c) (appendMachine 2 1) (appendManyTrace c n)
          (appendTraceFrom (List.replicate (n + c) 1) 1 (appendManyFinalHead c n)) (appendManySteps c n) (t + 1))
      exact composeTrace_steps (M1 := appendManyMachine c) (M2 := appendMachine 2 1)
        (trace1 := appendManyTrace c n)
        (trace2 := appendTraceFrom (List.replicate (n + c) 1) 1 (appendManyFinalHead c n))
        (T1 := appendManySteps c n) (T2 := (n + c) - appendManyFinalHead c n + 1)
        (appendManyMachine_valid c) ih4 ih5 ih8 ih9
        (by rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega)]; rfl)
        (by rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega), ih6]; simp)
        (by rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega), ih7, ih6]
            show List.replicate (n + c) 1 =
              updateTape (List.replicate (n + c) 1) (appendManyFinalHead c n)
                (tapeAt (List.replicate (n + c) 1) (appendManyFinalHead c n))
            exact (updateTape_tapeAt (by rw [List.length_replicate]; exact hfhlt)).symm)
        (by intro u hu
            rcases Nat.lt_or_ge (appendManyFinalHead c n + u) (n + c) with hlt | hge
            · have hin2 : ∀ s ∈ List.replicate (n + c) 1, 0 < s ∧ s < 2 := by
                intro s hs
                rw [List.mem_replicate] at hs
                obtain ⟨_, rfl⟩ := hs
                constructor
                · exact Nat.zero_lt_succ _
                · exact Nat.lt_succ_self _
              exact appendFrom_step_of_lt (input := List.replicate (n + c) 1) (L := 2) (c := 1) hin2
                (by rw [List.length_replicate]; exact hlt)
            · have : u = (n + c) - appendManyFinalHead c n := by omega
              rw [this]
              have h := appendFrom_step_length (input := List.replicate (n + c) 1) (L := 2) (c := 1)
                (h0 := appendManyFinalHead c n) (by rw [List.length_replicate]; omega)
              rw [List.length_replicate] at h
              exact h) t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.zero_le _)]; exact ih1
    · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.zero_le _)]; exact ih2
    · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.zero_le _)]; exact ih3
    · intro t ht
      have ht' : t < appendManySteps c n + 1 + ((n + c) - appendManyFinalHead c n + 1) := by
        rw [appendManySteps_succ] at ht; exact ht
      exact hsteps t ht'
    · rw [appendManySteps_succ, appendManyTrace_succ]
      rw [composeTrace_eq_of_gt (by omega)]
      rw [show appendManySteps c n + 1 + ((n + c) - appendManyFinalHead c n + 1) -
          appendManySteps c n - 1 = (n + c) - appendManyFinalHead c n + 1 from by omega]
      rw [appendTraceFrom_eq_of_lt (by rw [List.length_replicate]; omega)]
      rfl
    · rw [appendManySteps_succ, appendManyTrace_succ]
      rw [composeTrace_eq_of_gt (by omega)]
      rw [show appendManySteps c n + 1 + ((n + c) - appendManyFinalHead c n + 1) -
          appendManySteps c n - 1 = (n + c) - appendManyFinalHead c n + 1 from by omega]
      rw [appendTraceFrom_eq_of_lt (by rw [List.length_replicate]; omega)]
      rw [List.length_replicate]
      unfold appendManyFinalHead
      rw [if_neg (by omega : c + 1 ≠ 0)]
      show (n + c : Nat) = n + (c + 1) - 1; omega
    · rw [appendManySteps_succ, appendManyTrace_succ]
      rw [composeTrace_eq_of_gt (by omega)]
      rw [show appendManySteps c n + 1 + ((n + c) - appendManyFinalHead c n + 1) -
          appendManySteps c n - 1 = (n + c) - appendManyFinalHead c n + 1 from by omega]
      rw [appendTraceFrom_eq_of_lt (by rw [List.length_replicate]; omega)]
      rw [List.length_replicate, updateTape_replicate_succ_length]
      show List.replicate (n + c) 1 ++ [1] = List.replicate (n + (c + 1)) 1
      rw [show n + (c + 1) = (n + c) + 1 from by omega]
      exact List.replicate_append_singleton _ _
    · intro t ht
      rw [appendManySteps_succ] at ht
      rcases Nat.lt_or_ge t (appendManySteps c n) with hlt | hge
      · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.le_of_lt hlt)]
        have hb := ih9 t (Nat.le_of_lt hlt)
        show (appendManyTrace c n t).1 ≠ (appendManyMachine (c + 1)).accept
        rw [show (appendManyMachine (c + 1)).accept =
          (appendManyMachine c).states.length + 1 from rfl]
        omega
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.le_refl _)]
          rw [ih5, show (appendManyMachine (c + 1)).accept =
            (appendManyMachine c).states.length + 1 from rfl]
          have hb := ih9 (appendManySteps c n) (Nat.le_refl _)
          omega
        · rcases Nat.eq_or_lt_of_le (show appendManySteps c n + 1 ≤ t by omega) with rfl | hgt2
          · rw [appendManyTrace_succ, composeTrace_eq_handoff]
            show (appendManyMachine c).states.length + (appendMachine 2 1).start ≠
              (appendManyMachine (c + 1)).accept
            rw [show (appendManyMachine (c + 1)).accept =
              (appendManyMachine c).states.length + 1 from rfl]
            simp [appendMachine]
          · rw [appendManyTrace_succ, composeTrace_eq_of_gt hgt2]
            show (appendManyMachine c).states.length +
              (appendTraceFrom (List.replicate (n + c) 1) 1 (appendManyFinalHead c n)
                (t - appendManySteps c n - 1)).1 ≠
              (appendManyMachine (c + 1)).accept
            have hle : appendManyFinalHead c n + (t - appendManySteps c n - 1) ≤ n + c := by omega
            rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega)]
            rw [show (appendManyMachine (c + 1)).accept =
              (appendManyMachine c).states.length + 1 from rfl]
            simp
    · intro t ht
      rw [appendManySteps_succ] at ht
      have hlen : (appendManyMachine (c + 1)).states.length =
          (appendManyMachine c).states.length + 2 := by
        show (composeMachine (appendManyMachine c) (appendMachine 2 1)).states.length =
          (appendManyMachine c).states.length + 2
        rw [composeMachine_states_length]; rfl
      rcases Nat.lt_or_ge t (appendManySteps c n) with hlt | hge
      · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.le_of_lt hlt), hlen]
        exact Nat.lt_trans (ih9 t (Nat.le_of_lt hlt)) (by omega)
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · rw [appendManyTrace_succ, composeTrace_eq_of_le (Nat.le_refl _), hlen]
          exact Nat.lt_trans (ih9 (appendManySteps c n) (Nat.le_refl _)) (by omega)
        · rcases Nat.eq_or_lt_of_le (show appendManySteps c n + 1 ≤ t by omega) with rfl | hgt2
          · rw [appendManyTrace_succ, composeTrace_eq_handoff, hlen]
            simp [appendMachine]
          · rw [appendManyTrace_succ, composeTrace_eq_of_gt hgt2, hlen]
            by_cases hle : appendManyFinalHead c n + (t - appendManySteps c n - 1) ≤ n + c
            · rw [appendTraceFrom_eq_of_le (by rw [List.length_replicate]; omega)]
              simp only [Prod.fst, Prod.snd]
              omega
            · rw [appendTraceFrom_eq_of_lt (by rw [List.length_replicate]; omega)]
              simp only [Prod.fst, Prod.snd]
              omega

/-- `appendManyMachine c` acepta sobre un contador unario de `n ≥ 1`
    unos en `appendManySteps c n` pasos. -/
theorem appendMany_acceptingTrace (c n : Nat) (hn : 1 ≤ n) :
    AcceptingTrace (appendManyMachine c) (List.replicate n 1) (appendManySteps c n) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _, _, _⟩ := appendMany_trace_components c n hn
  exact ⟨appendManyTrace c n, h1, h2, h3, h4, h5⟩

/-- Escribir en la posicion `t` de `xs.take t ++ List.replicate
    (xs.length - t) 0` el simbolo `xs.getD t 0` avanza la lista
    escrita una posicion. -/
theorem updateTape_take_replicate {xs : List Symbol} {t : Nat} (h : t < xs.length) :
    updateTape (xs.take t ++ List.replicate (xs.length - t) 0) t (xs.getD t 0) =
      xs.take (t + 1) ++ List.replicate (xs.length - (t + 1)) 0 := by
  induction xs generalizing t with
  | nil => simp at h
  | cons a as ih =>
    cases t with
    | zero =>
      show updateTape (List.replicate (List.length (a :: as) - 0) 0) 0 a =
        (a :: as).take 1 ++ List.replicate (List.length (a :: as) - 1) 0
      rw [List.length_cons, Nat.sub_zero, List.replicate_succ]
      rfl
    | succ t =>
      have hlt : t < as.length := by
        have h2 := h; simp [List.length_cons] at h2; omega
      have hsub : List.length (a :: as) - (t + 1) = as.length - t := by
        simp [List.length_cons]
      have hsub2 : List.length (a :: as) - (t + 1 + 1) = as.length - (t + 1) := by
        simp [List.length_cons]
      rw [hsub, hsub2]
      show updateTape (a :: (as.take t ++ List.replicate (as.length - t) 0)) (t + 1) (as.getD t 0) =
        a :: (as.take (t + 1) ++ List.replicate (as.length - (t + 1)) 0)
      rw [show updateTape (a :: (as.take t ++ List.replicate (as.length - t) 0)) (t + 1) (as.getD t 0) =
          a :: updateTape (as.take t ++ List.replicate (as.length - t) 0) t (as.getD t 0) from rfl]
      rw [ih hlt]

/-- Sexto primitivo: escribir una lista de literales sobre cinta
    en blanco, una por paso, partiendo del cabezal `h0`. El estado
    `q` escribe `xs.getD q 0` y avanza; el estado `xs.length`
    acepta. No depende del simbolo leido. -/
def writeListMachine (xs : List Symbol) (L : Nat) : Machine where
  states := List.range (xs.length + 2)
  symbols := List.range L
  start := 0
  accept := xs.length + 1
  trans := fun q _s =>
    if q < xs.length then [(q + 1, xs.getD q 0, .Right)]
    else if q = xs.length then [(xs.length + 1, _s, .Stay)]
    else []

theorem writeListMachine_valid {xs : List Symbol} {L : Nat}
    (hxs : ∀ x ∈ xs, x < L) (hL : 1 ≤ L) : (writeListMachine xs L).Valid := by
  refine ⟨by simp [writeListMachine], by simp [writeListMachine],
    List.mem_range.mpr (by omega), by simp [writeListMachine],
    by simp [writeListMachine], ?_⟩
  intro q s _ hs tr htr
  unfold writeListMachine at htr
  by_cases hq : q < xs.length
  · simp [hq] at htr
    rcases htr with ⟨rfl, rfl, rfl⟩
    have hx : xs[q] < L := hxs _ (List.get_mem xs ⟨q, hq⟩)
    refine ⟨?_, ?_⟩
    · show q + 1 ∈ List.range (xs.length + 2)
      exact List.mem_range.mpr (by omega)
    · show xs[q] ∈ List.range L
      exact List.mem_range.mpr hx
  · by_cases hqe : q = xs.length
    · simp [hq, hqe] at htr
      rcases htr with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [writeListMachine], hs⟩
    · simp [hq, hqe] at htr

theorem writeListMachine_deterministic (xs : List Symbol) (L : Nat) :
    Deterministic (writeListMachine xs L) := by
  intro q s
  unfold writeListMachine
  by_cases hq : q < xs.length <;> by_cases hqe : q = xs.length <;> simp [hq, hqe]

/-- Traza explicita de `writeListMachine` sobre cinta en blanco de
    longitud `h0 + xs.length`. -/
def writeListTrace (xs : List Symbol) (h0 : Nat) (t : Nat) : Config :=
  if t ≤ xs.length then
    (t, h0 + t, List.replicate h0 0 ++ xs.take t ++ List.replicate (xs.length - t) 0)
  else (xs.length + 1, h0 + xs.length, List.replicate h0 0 ++ xs ++ [0])

theorem writeListTrace_eq_of_le {xs : List Symbol} {h0 t : Nat} (h : t ≤ xs.length) :
    writeListTrace xs h0 t =
      (t, h0 + t, List.replicate h0 0 ++ xs.take t ++ List.replicate (xs.length - t) 0) := by
  simp [writeListTrace, h]

theorem writeListTrace_eq_of_lt {xs : List Symbol} {h0 t : Nat} (h : xs.length < t) :
    writeListTrace xs h0 t =
      (xs.length + 1, h0 + xs.length, List.replicate h0 0 ++ xs ++ [0]) := by
  unfold writeListTrace
  rw [if_neg (Nat.not_le.mpr h)]

theorem updateTape_length_zero (l : List Symbol) :
    updateTape l l.length 0 = l ++ [0] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons]
    show updateTape (a :: as) (as.length + 1) 0 = (a :: as) ++ [0]
    rw [show updateTape (a :: as) (as.length + 1) 0 = a :: updateTape as as.length 0 from rfl, ih]
    rfl

/-- Paso de escritura: el estado `t` escribe `xs.getD t 0` y avanza. -/
theorem writeList_step {xs : List Symbol} {h0 t : Nat} (h : t < xs.length) :
    Step (writeListMachine xs (xs.length + 1)) (writeListTrace xs h0 t)
      (writeListTrace xs h0 (t + 1)) := by
  rw [writeListTrace_eq_of_le (Nat.le_of_lt h), writeListTrace_eq_of_le (by omega)]
  refine ⟨t + 1, xs.getD t 0, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (writeListMachine xs (xs.length + 1)).trans t
        (tapeAt (List.replicate h0 0 ++ xs.take t ++ List.replicate (xs.length - t) 0) (h0 + t)) =
        [(t + 1, xs.getD t 0, Move.Right)] := by
      unfold writeListMachine
      simp [h]
    rw [htrans]
    exact List.mem_singleton_self _
  · show List.replicate h0 0 ++ xs.take (t + 1) ++ List.replicate (xs.length - (t + 1)) 0 =
        updateTape (List.replicate h0 0 ++ xs.take t ++ List.replicate (xs.length - t) 0)
          (h0 + t) (xs.getD t 0)
    induction h0 generalizing t with
    | zero =>
      simpa using (updateTape_take_replicate h).symm
    | succ h0 ih =>
      have hpos : h0 + 1 + t = (h0 + t) + 1 := by omega
      rw [hpos, List.replicate_succ]
      show 0 :: (List.replicate h0 0 ++ xs.take (t + 1) ++ List.replicate (xs.length - (t + 1)) 0) =
        0 :: updateTape (List.replicate h0 0 ++ xs.take t ++ List.replicate (xs.length - t) 0)
          (h0 + t) (xs.getD t 0)
      congr 1
      exact ih h

/-- Paso de aceptacion: al llegar a la posicion `xs.length`, acepta. -/
theorem writeList_step_accept {xs : List Symbol} {h0 : Nat} :
    Step (writeListMachine xs (xs.length + 1)) (writeListTrace xs h0 xs.length)
      (writeListTrace xs h0 (xs.length + 1)) := by
  rw [writeListTrace_eq_of_le (Nat.le_refl _), writeListTrace_eq_of_lt (Nat.lt_succ_self _)]
  refine ⟨xs.length + 1, tapeAt (List.replicate h0 0 ++ xs.take xs.length ++
      List.replicate (xs.length - xs.length) 0) (h0 + xs.length), .Stay, ?_, rfl, rfl, ?_⟩
  · have htrans : (writeListMachine xs (xs.length + 1)).trans xs.length
        (tapeAt (List.replicate h0 0 ++ xs.take xs.length ++
          List.replicate (xs.length - xs.length) 0) (h0 + xs.length)) =
        [(xs.length + 1, tapeAt (List.replicate h0 0 ++ xs.take xs.length ++
          List.replicate (xs.length - xs.length) 0) (h0 + xs.length), Move.Stay)] := by
      unfold writeListMachine
      simp [Nat.lt_irrefl, Nat.le_refl]
    rw [htrans]
    exact List.mem_singleton_self _
  · show List.replicate h0 0 ++ xs ++ [0] =
        updateTape (List.replicate h0 0 ++ xs.take xs.length ++
          List.replicate (xs.length - xs.length) 0) (h0 + xs.length)
          (tapeAt (List.replicate h0 0 ++ xs.take xs.length ++
            List.replicate (xs.length - xs.length) 0) (h0 + xs.length))
    rw [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [show h0 + xs.length = (List.replicate h0 0 ++ xs).length from by
      rw [List.length_append, List.length_replicate]]
    rw [tapeAt_length, updateTape_length_zero]

/-- `writeListMachine` escribe la lista sobre cinta en blanco en
    `xs.length` pasos (mas uno de aceptacion). -/
theorem writeListMachine_acceptingTrace (xs : List Symbol) :
    AcceptingTrace (writeListMachine xs (xs.length + 1))
      (List.replicate xs.length 0) (xs.length + 1) := by
  refine ⟨writeListTrace xs 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [writeListTrace_eq_of_le (Nat.zero_le _)]; rfl
  · rw [writeListTrace_eq_of_le (Nat.zero_le _)]
  · rw [writeListTrace_eq_of_le (Nat.zero_le _)]; intro p; rfl
  · intro t ht
    rcases Nat.lt_or_ge t xs.length with hlt | hge
    · exact writeList_step hlt
    · have : t = xs.length := by omega
      rw [this]; exact writeList_step_accept
  · rw [writeListTrace_eq_of_lt (Nat.lt_succ_self _)]
    rfl

-- ---------------------------------------------------------------------------
-- Ronda 16: writeListMachine sobre cinta inicial arbitraria.
-- La traza anterior (writeListTrace) suponia cinta en blanco; aqui la
-- cinta inicial es una lista arbitraria input y el cabezal empieza en
-- h0. Esto es el primitivo necesario para escribir familias de clausulas
-- una tras otra sobre la misma cinta (composicion de writeListMachine).
-- ---------------------------------------------------------------------------

/-- drop (n + 1) l es drop 1 de drop n l. -/
theorem drop_succ_eq {l : List Symbol} (n : Nat) :
    List.drop (n + 1) l = List.drop 1 (List.drop n l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a as => exact ih

/-- Escribir en una concatenacion desplazada por la longitud del prefijo. -/
theorem updateTape_append {a b : List Symbol} {p s : Nat} :
    updateTape (a ++ b) (a.length + p) s = a ++ updateTape b p s := by
  induction a generalizing p with
  | nil => simp [List.length_nil]
  | cons x xs ih =>
    rw [List.length_cons]
    show updateTape (x :: (xs ++ b)) ((xs.length + 1) + p) s =
      x :: (xs ++ updateTape b p s)
    rw [show (xs.length + 1) + p = (xs.length + p) + 1 from by omega]
    show x :: updateTape (xs ++ b) (xs.length + p) s = x :: (xs ++ updateTape b p s)
    rw [ih]

/-- Escribir en la cabeza de una lista: el resto es drop 1. -/
theorem updateTape_zero {b : List Symbol} {s : Nat} :
    updateTape b 0 s = s :: List.drop 1 b := by
  cases b with
  | nil => rfl
  | cons x xs => rfl

/-- Escribir el simbolo t-esimo de xs en la posicion t de
    xs.take t ++ ys produce xs.take (t + 1) ++ drop 1 ys. -/
theorem updateTape_take_append {xs ys : List Symbol} {t : Nat} (h : t < xs.length) :
    updateTape (xs.take t ++ ys) t (xs.getD t 0) =
      xs.take (t + 1) ++ List.drop 1 ys := by
  have hget : xs.getD t 0 = xs[t] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  nth_rewrite 2 [show t = (xs.take t).length from by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]]
  rw [show (xs.take t).length = (xs.take t).length + 0 from by omega]
  rw [updateTape_append, updateTape_zero, hget]
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some]
  rw [List.append_assoc, List.cons_append, List.nil_append]

/-- Paso de escritura sobre cinta arbitraria: la posicion h0 + t de
    take h0 input ++ xs.take t ++ drop (h0 + t) input. -/
theorem updateTape_take_append_drop {input xs : List Symbol} {h0 t : Nat}
    (h0le : h0 ≤ input.length) (h : t < xs.length) :
    updateTape (List.take h0 input ++ xs.take t ++ List.drop (h0 + t) input)
        (h0 + t) (xs.getD t 0) =
      List.take h0 input ++ xs.take (t + 1) ++ List.drop (h0 + t + 1) input := by
  rw [List.append_assoc, drop_succ_eq]
  rw [show h0 + t = (List.take h0 input).length + t from by
    rw [List.length_take, Nat.min_eq_left h0le]]
  rw [updateTape_append, updateTape_take_append h]
  rw [List.append_assoc]

/-- Traza de writeListMachine sobre una cinta inicial arbitraria input,
    empezando con el cabezal en h0. La cinta en cada paso conserva el
    prefijo take h0 input, escribe xs.take t y deja intacto el resto
    drop (h0 + t) input. La rama final aplica updateTape al simbolo
    leido (la aceptacion escribe de vuelta), para que el paso final sea
    definicional. -/
def writeListTraceOn (input xs : List Symbol) (h0 t : Nat) : Config :=
  if t ≤ xs.length then
    (t, h0 + t, List.take h0 input ++ xs.take t ++ List.drop (h0 + t) input)
  else (xs.length + 1, h0 + xs.length,
    updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
      (h0 + xs.length)
      (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
        (h0 + xs.length)))

theorem writeListTraceOn_eq_of_le {input xs : List Symbol} {h0 t : Nat}
    (h : t ≤ xs.length) :
    writeListTraceOn input xs h0 t =
      (t, h0 + t, List.take h0 input ++ xs.take t ++ List.drop (h0 + t) input) := by
  simp [writeListTraceOn, h]

theorem writeListTraceOn_eq_of_lt {input xs : List Symbol} {h0 t : Nat}
    (h : xs.length < t) :
    writeListTraceOn input xs h0 t =
      (xs.length + 1, h0 + xs.length,
        updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
          (h0 + xs.length)
          (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
            (h0 + xs.length))) := by
  unfold writeListTraceOn
  rw [if_neg (Nat.not_le.mpr h)]

/-- Cinta final cuando la posicion de aceptacion esta dentro de input:
    reescribir el simbolo leido no altera la cinta. -/
theorem writeListTraceOn_final_tape {input xs : List Symbol} {h0 : Nat}
    (h0le : h0 ≤ input.length) (h : h0 + xs.length < input.length) :
    (writeListTraceOn input xs h0 (xs.length + 1)).2.2 =
      List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input := by
  rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
  apply updateTape_tapeAt
  rw [List.length_append, List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left h0le]
  omega

/-- Paso de escritura de writeListMachine sobre cinta arbitraria. -/
theorem writeListOn_step {input xs : List Symbol} {L h0 t : Nat}
    (h0le : h0 ≤ input.length) (h : t < xs.length) :
    Step (writeListMachine xs L) (writeListTraceOn input xs h0 t)
      (writeListTraceOn input xs h0 (t + 1)) := by
  rw [writeListTraceOn_eq_of_le (Nat.le_of_lt h),
    writeListTraceOn_eq_of_le (by omega)]
  refine ⟨t + 1, xs.getD t 0, .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (writeListMachine xs L).trans t (tapeAt
        (List.take h0 input ++ xs.take t ++ List.drop (h0 + t) input) (h0 + t)) =
        [(t + 1, xs.getD t 0, Move.Right)] := by
      unfold writeListMachine
      simp [h]
    rw [htrans]
    exact List.mem_singleton_self _
  · show List.take h0 input ++ xs.take (t + 1) ++ List.drop (h0 + t + 1) input =
        updateTape (List.take h0 input ++ xs.take t ++ List.drop (h0 + t) input)
          (h0 + t) (xs.getD t 0)
    exact (updateTape_take_append_drop h0le h).symm

/-- Paso de aceptacion de writeListMachine sobre cinta arbitraria:
    escribe de vuelta el simbolo leido y se detiene. -/
theorem writeListOn_step_accept {input xs : List Symbol} {L h0 : Nat} :
    Step (writeListMachine xs L) (writeListTraceOn input xs h0 xs.length)
      (writeListTraceOn input xs h0 (xs.length + 1)) := by
  rw [writeListTraceOn_eq_of_le (Nat.le_refl _),
    writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
  refine ⟨xs.length + 1, tapeAt (List.take h0 input ++ xs.take xs.length ++
      List.drop (h0 + xs.length) input) (h0 + xs.length), .Stay, ?_, rfl, rfl, ?_⟩
  · have htrans : (writeListMachine xs L).trans xs.length
        (tapeAt (List.take h0 input ++ xs.take xs.length ++
          List.drop (h0 + xs.length) input) (h0 + xs.length)) =
        [(xs.length + 1, tapeAt (List.take h0 input ++ xs.take xs.length ++
          List.drop (h0 + xs.length) input) (h0 + xs.length), Move.Stay)] := by
      unfold writeListMachine
      simp
    rw [htrans]
    exact List.mem_singleton_self _
  · rw [List.take_length]


/-- Componentes de la traza de writeListMachine sobre cinta arbitraria
    (forma conjuntiva, como appendFrom_trace_components: no exige
    cabezal inicial 0). -/
theorem writeListOn_trace_components {input xs : List Symbol} {L h0 : Nat}
    (h0le : h0 ≤ input.length) :
    (writeListTraceOn input xs h0 0).1 = (writeListMachine xs L).start ∧
    (writeListTraceOn input xs h0 0).2.1 = h0 ∧
    (∀ p, tapeAt (writeListTraceOn input xs h0 0).2.2 p = tapeAt input p) ∧
    (∀ t, t < xs.length + 1 →
      Step (writeListMachine xs L) (writeListTraceOn input xs h0 t)
        (writeListTraceOn input xs h0 (t + 1))) ∧
    (writeListTraceOn input xs h0 (xs.length + 1)).1 =
      (writeListMachine xs L).accept := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le _)]; rfl
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le _)]; simp
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le _)]
    simp [List.take_zero, Nat.add_zero, List.take_append_drop]
  · intro t ht
    rcases Nat.lt_or_ge t xs.length with hlt | hge
    · exact writeListOn_step h0le hlt
    · have hte : t = xs.length := by omega
      rw [hte]
      exact writeListOn_step_accept
  · rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]; rfl

/-- writeListMachine acepta desde cualquier cinta inicial, en
    xs.length + 1 pasos (el cabezal empieza en 0). -/
theorem writeListOn_acceptingTrace {xs : List Symbol} {L : Nat}
    (input : List Symbol) :
    AcceptingTrace (writeListMachine xs L) input (xs.length + 1) := by
  have hc := writeListOn_trace_components (input := input) (xs := xs) (L := L)
    (h0 := 0) (Nat.zero_le _)
  refine ⟨writeListTraceOn input xs 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.1
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le _)]
  · exact hc.2.2.1
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2


/-- drop de una lista de copias. -/
theorem drop_replicate_aux {a : Nat} : ∀ (n m : Nat),
    List.drop n (List.replicate m a) = List.replicate (m - n) a := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ, List.drop_cons (Nat.succ_pos _)]
      rw [show n + 1 - 1 = n from by omega,
        show m + 1 - (n + 1) = m - n from by omega]
      exact ih m

/-- Cinta final de writeListMachine sobre cinta en blanco de
    longitud m > xs.length. -/
theorem writeListTraceOn_replicate_final {xs : List Symbol} {m : Nat}
    (h : xs.length < m) :
    (writeListTraceOn (List.replicate m 0) xs 0 (xs.length + 1)).2.2 =
      xs ++ List.replicate (m - xs.length) 0 := by
  have h1 := writeListTraceOn_final_tape (input := List.replicate m 0) (xs := xs)
    (h0 := 0) (Nat.zero_le _)
    (by rw [List.length_replicate]; simpa using h)
  rw [h1]
  simp [drop_replicate_aux]

/-- Primera composicion de dos escrituras de listas: escribir xs y
    luego ys sobre la misma cinta en blanco deja la cinta
    xs ++ ys ++ [0] (ver writeListConcat_final_config). -/
theorem writeListConcat_acceptingTrace {xs ys : List Symbol} {L : Nat}
    (hxs : ∀ x ∈ xs, x < L) (hys : ∀ y ∈ ys, y < L) (hL : 1 ≤ L) :
    AcceptingTrace (composeMachine (writeListMachine xs L) (writeListMachine ys L))
      (List.replicate (xs.length + ys.length + 1) 0)
      ((xs.length + 1) + 1 + (ys.length + 1)) := by
  have htape1 := writeListTraceOn_replicate_final (xs := xs)
    (m := xs.length + ys.length + 1) (by omega)
  have htape1' : (writeListTraceOn (List.replicate (xs.length + ys.length + 1) 0)
      xs 0 (xs.length + 1)).2.2 = xs ++ List.replicate (ys.length + 1) 0 := by
    rw [htape1, show xs.length + ys.length + 1 - xs.length = ys.length + 1 from by omega]
  have hc1 := writeListOn_trace_components
    (input := List.replicate (xs.length + ys.length + 1) 0) (xs := xs) (L := L)
    (h0 := 0) (Nat.zero_le _)
  have h0le2 : xs.length ≤ (xs ++ List.replicate (ys.length + 1) 0).length := by
    rw [List.length_append, List.length_replicate]; omega
  have hc2 := writeListOn_trace_components
    (input := xs ++ List.replicate (ys.length + 1) 0) (xs := ys) (L := L)
    (h0 := xs.length) h0le2
  refine composeMachine_acceptingTrace
    (M1 := writeListMachine xs L) (M2 := writeListMachine ys L)
    (input := List.replicate (xs.length + ys.length + 1) 0)
    (trace1 := writeListTraceOn (List.replicate (xs.length + ys.length + 1) 0) xs 0)
    (trace2 := writeListTraceOn (xs ++ List.replicate (ys.length + 1) 0) ys xs.length)
    (T1 := xs.length + 1) (T2 := ys.length + 1)
    (writeListMachine_valid hxs hL) (writeListMachine_valid hys hL)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hc1.1
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le _)]
  · exact hc1.2.2.1
  · exact hc1.2.2.2.1
  · rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]; rfl
  · intro t ht hcon
    rw [writeListTraceOn_eq_of_le (by omega : t ≤ xs.length)] at hcon
    have hte : t = xs.length + 1 := by simpa [writeListMachine] using hcon
    omega
  · intro t ht
    rcases Nat.lt_or_ge t (xs.length + 1) with hlt | hge
    · rw [writeListTraceOn_eq_of_le (by omega : t ≤ xs.length)]
      show t < (List.range (xs.length + 2)).length
      rw [List.length_range]; omega
    · have hte : t = xs.length + 1 := by omega
      rw [hte, writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
      show xs.length + 1 < (List.range (xs.length + 2)).length
      rw [List.length_range]; omega
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le ys.length)]; rfl
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le ys.length),
      writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]; simp
  · have hLHS : (writeListTraceOn (xs ++ List.replicate (ys.length + 1) 0)
        ys xs.length 0).2.2 = xs ++ List.replicate (ys.length + 1) 0 := by
      rw [writeListTraceOn_eq_of_le (Nat.zero_le ys.length)]
      simp [Nat.add_zero, List.take_append_drop]
    have hT1head : (writeListTraceOn (List.replicate (xs.length + ys.length + 1) 0)
        xs 0 (xs.length + 1)).2.1 = xs.length := by
      rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]; simp
    have hlt : xs.length < (xs ++ List.replicate (ys.length + 1) 0).length := by
      rw [List.length_append, List.length_replicate]; omega
    rw [hLHS, htape1', hT1head]
    exact (updateTape_tapeAt hlt).symm
  · exact hc2.2.2.2.1
  · intro t ht
    rcases Nat.lt_or_ge t (ys.length + 1) with hlt | hge
    · rw [writeListTraceOn_eq_of_le (by omega : t ≤ ys.length)]
      show t < (List.range (ys.length + 2)).length
      rw [List.length_range]; omega
    · have hte : t = ys.length + 1 := by omega
      rw [hte, writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
      show ys.length + 1 < (List.range (ys.length + 2)).length
      rw [List.length_range]; omega
  · rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]; rfl

/-- Configuracion final de la composicion: estado aceptante
    desplazado, cabezal en xs.length + ys.length y cinta
    xs ++ ys ++ [0]. -/
theorem writeListConcat_final_config {xs ys : List Symbol} {L : Nat}
    (hxs : ∀ x ∈ xs, x < L) (hys : ∀ y ∈ ys, y < L) (hL : 1 ≤ L) :
    (composeTrace (writeListMachine xs L) (writeListMachine ys L)
      (writeListTraceOn (List.replicate (xs.length + ys.length + 1) 0) xs 0)
      (writeListTraceOn (xs ++ List.replicate (ys.length + 1) 0) ys xs.length)
      (xs.length + 1) ((xs.length + 1) + 1 + (ys.length + 1))).1 =
        (writeListMachine xs L).states.length + (ys.length + 1) ∧
    (composeTrace (writeListMachine xs L) (writeListMachine ys L)
      (writeListTraceOn (List.replicate (xs.length + ys.length + 1) 0) xs 0)
      (writeListTraceOn (xs ++ List.replicate (ys.length + 1) 0) ys xs.length)
      (xs.length + 1) ((xs.length + 1) + 1 + (ys.length + 1))).2.1 =
        xs.length + ys.length ∧
    (composeTrace (writeListMachine xs L) (writeListMachine ys L)
      (writeListTraceOn (List.replicate (xs.length + ys.length + 1) 0) xs 0)
      (writeListTraceOn (xs ++ List.replicate (ys.length + 1) 0) ys xs.length)
      (xs.length + 1) ((xs.length + 1) + 1 + (ys.length + 1))).2.2 =
        xs ++ ys ++ [0] := by
  rw [composeTrace_eq_of_gt
    (by omega : (xs.length + 1) + 1 < (xs.length + 1) + 1 + (ys.length + 1))]
  rw [show (xs.length + 1) + 1 + (ys.length + 1) - (xs.length + 1) - 1 =
      ys.length + 1 from by omega]
  rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · have h1 : List.take xs.length (xs ++ List.replicate (ys.length + 1) 0) = xs := by
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have h2 : List.drop (xs.length + ys.length)
        (xs ++ List.replicate (ys.length + 1) 0) = List.replicate 1 0 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
      rw [show xs.length + ys.length - xs.length = ys.length from by omega,
        drop_replicate_aux]
      rw [show ys.length + 1 - ys.length = 1 from by omega, List.nil_append]
    rw [h1, h2]
    refine updateTape_tapeAt ?_
    rw [List.length_append, List.length_append, List.length_replicate]; omega

end PvsNP
