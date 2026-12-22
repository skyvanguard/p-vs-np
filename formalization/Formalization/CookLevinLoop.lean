-- CookLevinLoop: la maquina de bucle. Itera un cuerpo B sobre
-- una zona de trabajo de longitud fija w mientras un contador
-- unario (tras el trabajo) no se agota. Estados:
--   B.states ++ barrido derecho (w) ++ decremento (5) ++
--   chequeo (1) ++ barrido izquierdo (w) ++ aceptacion (1).
-- El chequeo lee la celda w tras el decremento: 1 -> volver a B;
-- 0 -> aceptar. El cuerpo B debe partir de cabezal 0 y devolver
-- el cabezal a 0 preservando el contador (ver LoopBody).

import Formalization.CookLevinDecrementGeneral

namespace PvsNP

/-- Desplazamiento de los estados de decremento dentro de loopMachine. -/
abbrev loopDecOff (B : Machine) (w : Nat) : Nat := B.states.length + w

/-- Desplazamiento del estado de chequeo. -/
abbrev loopCheckOff (B : Machine) (w : Nat) : Nat := B.states.length + w + 5

/-- Desplazamiento de los estados de barrido izquierdo. -/
abbrev loopScanLOff (B : Machine) (w : Nat) : Nat := B.states.length + w + 6

/-- Estado final de loopMachine. -/
abbrev loopAccept (B : Machine) (w : Nat) : Nat := B.states.length + w + 6 + w

def loopMachine (B : Machine) (w : Nat) : Machine where
  states := B.states ++ List.map (fun i => B.states.length + i) (List.range w) ++
    List.map (fun i => loopDecOff B w + i) (List.range 5) ++
    [loopCheckOff B w] ++
    List.map (fun i => loopScanLOff B w + i) (List.range w) ++
    [loopAccept B w]
  symbols := List.range (Nat.max B.symbols.length 3)
  start := B.start
  accept := loopAccept B w
  trans := fun q s =>
    if hq : q ∈ B.states then
      (B.trans q s).map (fun tr =>
        if tr.1 = B.accept then
          (if w = 0 then loopDecOff B w else B.states.length, tr.2.1, tr.2.2)
        else tr)
    else if hq : q ∈ List.map (fun i => B.states.length + i) (List.range w) then
      let i := q - B.states.length
      if i + 1 < w then [(B.states.length + (i + 1), s, .Right)]
      else [(loopDecOff B w, s, .Stay)]
    else if hq : q ∈ List.map (fun i => loopDecOff B w + i) (List.range 5) then
      let d := q - loopDecOff B w
      ((decrementFromMachine 3).trans d s).map (fun tr =>
        if tr.1 = 4 then (loopCheckOff B w, tr.2.1, .Stay)
        else (loopDecOff B w + tr.1, tr.2.1, tr.2.2))
    else if q = loopCheckOff B w then
      if s = 1 then [(if w = 0 then B.start else loopScanLOff B w, s, .Stay)]
      else if s = 0 then [(loopAccept B w, s, .Stay)]
      else []
    else if hq : q ∈ List.map (fun i => loopScanLOff B w + i) (List.range w) then
      let i := q - loopScanLOff B w
      if i + 1 < w then [(loopScanLOff B w + (i + 1), s, .Left)]
      else [(B.start, s, .Left)]
    else if q = loopAccept B w then [(q, s, .Stay)]
    else []

/-- El cuerpo B parte de un estado valido. -/
theorem loopMachine_states_eq (B : Machine) (w : Nat) :
    (loopMachine B w).states =
      B.states ++ List.map (fun i => B.states.length + i) (List.range w) ++
      List.map (fun i => loopDecOff B w + i) (List.range 5) ++
      [loopCheckOff B w] ++
      List.map (fun i => loopScanLOff B w + i) (List.range w) ++
      [loopAccept B w] := rfl

theorem loopMachine_symbols_eq (B : Machine) (w : Nat) :
    (loopMachine B w).symbols = List.range (Nat.max B.symbols.length 3) := rfl

theorem loopMachine_start_eq (B : Machine) (w : Nat) :
    (loopMachine B w).start = B.start := rfl

theorem loopMachine_accept_eq (B : Machine) (w : Nat) :
    (loopMachine B w).accept = loopAccept B w := rfl

/-- Pertenencia de los desplazamientos a los estados de loopMachine. -/
theorem mem_loopMachine_body {B : Machine} {w : Nat} {q : Nat} (h : q ∈ B.states) :
    q ∈ (loopMachine B w).states := by
  rw [loopMachine_states_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h))))

theorem mem_loopMachine_scanR {B : Machine} {w i : Nat} (h : i < w) :
    B.states.length + i ∈ (loopMachine B w).states := by
  rw [loopMachine_states_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩)))))

theorem mem_loopMachine_dec {B : Machine} {w d : Nat} (h : d < 5) :
    loopDecOff B w + d ∈ (loopMachine B w).states := by
  rw [loopMachine_states_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _
      (List.mem_map.mpr ⟨d, List.mem_range.mpr h, rfl⟩))))

theorem mem_loopMachine_check {B : Machine} {w : Nat} :
    loopCheckOff B w ∈ (loopMachine B w).states := by
  rw [loopMachine_states_eq]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_singleton_self _)))

theorem mem_loopMachine_scanL {B : Machine} {w i : Nat} (h : i < w) :
    loopScanLOff B w + i ∈ (loopMachine B w).states := by
  rw [loopMachine_states_eq]
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩))

theorem mem_loopMachine_accept {B : Machine} {w : Nat} :
    loopAccept B w ∈ (loopMachine B w).states := by
  rw [loopMachine_states_eq]
  exact List.mem_append_right _ (List.mem_singleton_self _)


theorem range_append_map {m n : Nat} :
    List.range (m + n) = List.range m ++ List.map (fun i => m + i) (List.range n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, List.range_succ, ih, List.range_succ]
    simp [List.map_append]

theorem map_add_range_add {m n k : Nat} :
    List.map (fun i => m + i) (List.range (n + k)) =
      List.map (fun i => m + i) (List.range n) ++
      List.map (fun j => m + (n + j)) (List.range k) := by
  rw [range_append_map, List.map_append, List.map_map]
  rfl

theorem map_add_range_add' {c n0 n k : Nat} :
    List.map (fun i => c + (n0 + i)) (List.range (n + k)) =
      List.map (fun i => c + (n0 + i)) (List.range n) ++
      List.map (fun j => c + (n0 + (n + j))) (List.range k) := by
  rw [range_append_map, List.map_append, List.map_map]
  rfl

/-- Desplazar un rango por uno. -/
theorem map_range_shift {c w : Nat} :
    List.map (fun j => c + j) (List.range w) ++ [c + w] =
      [c] ++ List.map (fun i => c + 1 + i) (List.range w) := by
  induction w generalizing c with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    rw [ih, List.append_assoc]
    rw [List.map_append, List.map_singleton]
    congr 1
    congr 1
    ring

/-- El bloque final de estados (chequeo, barrido izquierdo y aceptacion). -/
theorem loopStates_final_block {B : Machine} {w : Nat} :
    List.map (fun j => B.states.length + (w + (5 + j))) (List.range (1 + (w + 1))) =
      [loopCheckOff B w] ++
      List.map (fun i => loopScanLOff B w + i) (List.range w) ++
      [loopAccept B w] := by
  simp only [loopCheckOff, loopScanLOff, loopAccept]
  induction w with
  | zero => simp [List.range_succ]
  | succ w ih =>
    rw [show 1 + (w + 1 + 1) = (w + 1 + 1) + 1 from by ring, List.range_succ, List.map_append]
    rw [show w + 1 + 1 = (w + 1) + 1 from by ring, List.range_succ, List.map_append]
    simp only [List.map_singleton]
    have h1 : (fun j => B.states.length + ((w + 1) + (5 + j))) =
        fun j => ((B.states.length + (w + 1)) + 5) + j := by funext j; ring
    rw [h1]
    have h2 : B.states.length + ((w + 1) + (5 + (w + 1))) =
        ((B.states.length + (w + 1)) + 5) + (w + 1) := by ring
    rw [h2, map_range_shift]
    congr 1
    · ring
    all_goals (apply List.map_congr; intro x _; ring)

theorem loopMachine_states_eq_range {B : Machine} {w : Nat} (hB : B.Valid) :
    (loopMachine B w).states = List.range (B.states.length + w + 5 + 1 + w + 1) := by
  rw [loopMachine_states_eq, hB.2.2.2.1]
  simp only [List.length_range]
  conv_rhs => rw [show B.states.length + w + 5 + 1 + w + 1 =
        B.states.length + (w + 5 + 1 + w + 1) from by ring, range_append_map]
  have hmap : List.map (fun i => B.states.length + i) (List.range (w + 5 + 1 + w + 1)) =
      List.map (fun i => B.states.length + i) (List.range w) ++
      List.map (fun i => loopDecOff B w + i) (List.range 5) ++
      [loopCheckOff B w] ++
      List.map (fun i => loopScanLOff B w + i) (List.range w) ++
      [loopAccept B w] := by
    rw [show w + 5 + 1 + w + 1 = w + (5 + 1 + w + 1) from by ring, map_add_range_add]
    rw [show 5 + 1 + w + 1 = 5 + (1 + w + 1) from by ring,
      map_add_range_add' (c := B.states.length) (n0 := w) (n := 5) (k := 1 + w + 1)]
    rw [show 1 + w + 1 = 1 + (w + 1) from by ring, loopStates_final_block]
    simp only [List.append_assoc, loopDecOff, Nat.add_assoc]
  rw [hmap]
  simp only [List.append_assoc]

theorem loopMachine_trans_body {B : Machine} {w q s : Nat} (hq : q ∈ B.states) :
    (loopMachine B w).trans q s =
      (B.trans q s).map (fun tr =>
        if tr.1 = B.accept then
          (if w = 0 then loopDecOff B w else B.states.length, tr.2.1, tr.2.2)
        else tr) := by
  unfold loopMachine
  dsimp only
  rw [dif_pos hq]

theorem loopMachine_trans_scanR {B : Machine} {w q s : Nat}
    (hq1 : q ∉ B.states)
    (hq2 : q ∈ List.map (fun i => B.states.length + i) (List.range w)) :
    (loopMachine B w).trans q s =
      if (q - B.states.length) + 1 < w then
        [(B.states.length + ((q - B.states.length) + 1), s, .Right)]
      else [(loopDecOff B w, s, .Stay)] := by
  unfold loopMachine
  dsimp only
  rw [dif_neg hq1, dif_pos hq2]

theorem loopMachine_trans_dec {B : Machine} {w q s : Nat}
    (hq1 : q ∉ B.states)
    (hq2 : q ∉ List.map (fun i => B.states.length + i) (List.range w))
    (hq3 : q ∈ List.map (fun i => loopDecOff B w + i) (List.range 5)) :
    (loopMachine B w).trans q s =
      ((decrementFromMachine 3).trans (q - loopDecOff B w) s).map (fun tr =>
        if tr.1 = 4 then (loopCheckOff B w, tr.2.1, .Stay)
        else (loopDecOff B w + tr.1, tr.2.1, tr.2.2)) := by
  unfold loopMachine
  dsimp only
  rw [dif_neg hq1, dif_neg hq2, dif_pos hq3]

theorem loopMachine_trans_check {B : Machine} {w q s : Nat}
    (hq1 : q ∉ B.states)
    (hq2 : q ∉ List.map (fun i => B.states.length + i) (List.range w))
    (hq3 : q ∉ List.map (fun i => loopDecOff B w + i) (List.range 5))
    (hq4 : q = loopCheckOff B w) :
    (loopMachine B w).trans q s =
      if s = 1 then [(if w = 0 then B.start else loopScanLOff B w, s, .Stay)]
      else if s = 0 then [(loopAccept B w, s, .Stay)]
      else [] := by
  unfold loopMachine
  dsimp only
  rw [dif_neg hq1, dif_neg hq2, dif_neg hq3, if_pos hq4]

theorem loopMachine_trans_scanL {B : Machine} {w q s : Nat}
    (hq1 : q ∉ B.states)
    (hq2 : q ∉ List.map (fun i => B.states.length + i) (List.range w))
    (hq3 : q ∉ List.map (fun i => loopDecOff B w + i) (List.range 5))
    (hq4 : q ≠ loopCheckOff B w)
    (hq5 : q ∈ List.map (fun i => loopScanLOff B w + i) (List.range w)) :
    (loopMachine B w).trans q s =
      if (q - loopScanLOff B w) + 1 < w then
        [(loopScanLOff B w + ((q - loopScanLOff B w) + 1), s, .Left)]
      else [(B.start, s, .Left)] := by
  unfold loopMachine
  dsimp only
  rw [dif_neg hq1, dif_neg hq2, dif_neg hq3, if_neg hq4, dif_pos hq5]

theorem loopMachine_trans_accept {B : Machine} {w q s : Nat}
    (hq1 : q ∉ B.states)
    (hq2 : q ∉ List.map (fun i => B.states.length + i) (List.range w))
    (hq3 : q ∉ List.map (fun i => loopDecOff B w + i) (List.range 5))
    (hq4 : q ≠ loopCheckOff B w)
    (hq5 : q ∉ List.map (fun i => loopScanLOff B w + i) (List.range w))
    (hq6 : q = loopAccept B w) :
    (loopMachine B w).trans q s = [(q, s, .Stay)] := by
  unfold loopMachine
  dsimp only
  rw [dif_neg hq1, dif_neg hq2, dif_neg hq3, if_neg hq4, dif_neg hq5, if_pos hq6]

theorem loopMachine_trans_else {B : Machine} {w q s : Nat}
    (hq1 : q ∉ B.states)
    (hq2 : q ∉ List.map (fun i => B.states.length + i) (List.range w))
    (hq3 : q ∉ List.map (fun i => loopDecOff B w + i) (List.range 5))
    (hq4 : q ≠ loopCheckOff B w)
    (hq5 : q ∉ List.map (fun i => loopScanLOff B w + i) (List.range w))
    (hq6 : q ≠ loopAccept B w) :
    (loopMachine B w).trans q s = [] := by
  unfold loopMachine
  dsimp only
  rw [dif_neg hq1, dif_neg hq2, dif_neg hq3, if_neg hq4, dif_neg hq5, if_neg hq6]


theorem loopMachine_valid {B : Machine} {w : Nat} (hB : B.Valid) (hBsym : 3 ≤ B.symbols.length) : (loopMachine B w).Valid := by
  have hsym : (loopMachine B w).symbols = List.range (Nat.max B.symbols.length 3) :=
    loopMachine_symbols_eq B w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loopMachine_start_eq]
    exact mem_loopMachine_body hB.1
  · rw [loopMachine_accept_eq]
    exact mem_loopMachine_accept
  · rw [hsym]
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (Nat.le_max_right _ _))
  · rw [loopMachine_states_eq_range hB]
    congr 1
    rw [List.length_range]
  · rw [hsym]
    simp
  · intro q s hq hs tr htr
    rw [hsym, List.mem_range] at hs
    by_cases hq1 : q ∈ B.states
    · rw [loopMachine_trans_body hq1, List.mem_map] at htr
      obtain ⟨tr0, htr0, rfl⟩ := htr
      have hsB : s ∈ B.symbols := by
        rw [hB.2.2.2.2.1]
        rw [show B.symbols.length.max 3 = B.symbols.length from Nat.max_eq_left hBsym] at hs
        exact List.mem_range.mpr hs
      have htr0V := hB.2.2.2.2.2 q s hq1 hsB tr0 htr0
      by_cases hacc : tr0.1 = B.accept
      · rw [if_pos hacc]
        constructor
        · by_cases hw : w = 0
          · rw [if_pos hw]
            exact mem_loopMachine_dec (d := 0) (by omega)
          · rw [if_neg hw]
            exact mem_loopMachine_scanR (i := 0) (by omega)
        · rw [hsym]
          have hsymB : tr0.2.1 ∈ B.symbols := htr0V.2
          rw [hB.2.2.2.2.1] at hsymB
          exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hsymB) (Nat.le_max_left _ _))
      · rw [if_neg hacc]
        constructor
        · exact mem_loopMachine_body htr0V.1
        · rw [hsym]
          have hsymB : tr0.2.1 ∈ B.symbols := htr0V.2
          rw [hB.2.2.2.2.1] at hsymB
          exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hsymB) (Nat.le_max_left _ _))
    · by_cases hq2 : q ∈ List.map (fun i => B.states.length + i) (List.range w)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq2
        rw [List.mem_range] at hi
        rw [loopMachine_trans_scanR hq1 hq2] at htr
        by_cases hlt : (B.states.length + i - B.states.length) + 1 < w
        · rw [if_pos hlt, List.mem_singleton] at htr
          rw [htr]
          constructor
          · exact mem_loopMachine_scanR (i := (B.states.length + i - B.states.length) + 1) (by omega)
          · rw [hsym]; exact List.mem_range.mpr hs
        · rw [if_neg hlt, List.mem_singleton] at htr
          rw [htr]
          constructor
          · exact mem_loopMachine_dec (d := 0) (by omega)
          · rw [hsym]; exact List.mem_range.mpr hs
      · by_cases hq3 : q ∈ List.map (fun i => loopDecOff B w + i) (List.range 5)
        · rw [loopMachine_trans_dec hq1 hq2 hq3, List.mem_map] at htr
          obtain ⟨tr0, htr0, rfl⟩ := htr
          obtain ⟨d, hd, hqd⟩ := List.mem_map.mp hq3
          rw [List.mem_range] at hd
          have hqd' : q - loopDecOff B w = d := by omega
          rw [hqd'] at htr0
          by_cases hs3 : s < 3
          · have hsdec : s ∈ (decrementFromMachine 3).symbols := by
              show s ∈ List.range 3
              exact List.mem_range.mpr hs3
            have hdec := (decrementFromMachine_valid (L := 3) (by omega)).2.2.2.2.2 d s
              (List.mem_range.mpr hd) hsdec tr0 htr0
            by_cases h4 : tr0.1 = 4
            · rw [if_pos h4]
              constructor
              · exact mem_loopMachine_check
              · rw [hsym]
                have hsymD : tr0.2.1 ∈ (decrementFromMachine 3).symbols := hdec.2
                change tr0.2.1 ∈ List.range 3 at hsymD
                exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hsymD) (Nat.le_max_right _ _))
            · rw [if_neg h4]
              constructor
              · have h1 : tr0.1 ∈ (decrementFromMachine 3).states := hdec.1
                change tr0.1 ∈ List.range 5 at h1
                have h2 : tr0.1 < 5 := List.mem_range.mp h1
                exact mem_loopMachine_dec (by omega)
              · rw [hsym]
                have hsymD : tr0.2.1 ∈ (decrementFromMachine 3).symbols := hdec.2
                change tr0.2.1 ∈ List.range 3 at hsymD
                exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hsymD) (Nat.le_max_right _ _))
          · have hnil : (decrementFromMachine 3).trans d s = [] := by
              unfold decrementFromMachine
              dsimp only
              rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
                simp [show ¬ s = 1 from by omega, show ¬ s = 2 from by omega, show ¬ s = 0 from by omega]
            rw [hnil] at htr0
            simp at htr0
        · by_cases hq4 : q = loopCheckOff B w
          · rw [loopMachine_trans_check hq1 hq2 hq3 hq4] at htr
            by_cases hs1 : s = 1
            · rw [if_pos hs1, List.mem_singleton] at htr
              rw [htr]
              constructor
              by_cases hw : w = 0
              · rw [if_pos hw]
                exact mem_loopMachine_body hB.1
              · rw [if_neg hw]
                exact mem_loopMachine_scanL (i := 0) (by omega)
              · rw [hsym]; exact List.mem_range.mpr hs
            · by_cases hs0 : s = 0
              · rw [if_neg hs1, if_pos hs0, List.mem_singleton] at htr
                rw [htr]
                constructor
                · exact mem_loopMachine_accept
                · rw [hsym]; exact List.mem_range.mpr hs
              · rw [if_neg hs1, if_neg hs0] at htr
                simp at htr
          · by_cases hq5 : q ∈ List.map (fun i => loopScanLOff B w + i) (List.range w)
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq5
              rw [List.mem_range] at hi
              rw [loopMachine_trans_scanL hq1 hq2 hq3 hq4 hq5] at htr
              by_cases hlt : (loopScanLOff B w + i - loopScanLOff B w) + 1 < w
              · rw [if_pos hlt, List.mem_singleton] at htr
                rw [htr]
                constructor
                · exact mem_loopMachine_scanL (by omega)
                · rw [hsym]; exact List.mem_range.mpr hs
              · rw [if_neg hlt, List.mem_singleton] at htr
                rw [htr]
                constructor
                · exact mem_loopMachine_body hB.1
                · rw [hsym]; exact List.mem_range.mpr hs
            · by_cases hq6 : q = loopAccept B w
              · rw [loopMachine_trans_accept hq1 hq2 hq3 hq4 hq5 hq6, List.mem_singleton] at htr
                rw [htr]
                constructor
                · rw [hq6]
                  exact mem_loopMachine_accept
                · rw [hsym]; exact List.mem_range.mpr hs
              · rw [loopMachine_trans_else hq1 hq2 hq3 hq4 hq5 hq6] at htr
                simp at htr

theorem loopMachine_deterministic {B : Machine} {w : Nat} (hB : Deterministic B) :
    Deterministic (loopMachine B w) := by
  intro q s
  by_cases hq1 : q ∈ B.states
  · rw [loopMachine_trans_body hq1, List.length_map]
    exact hB q s
  · by_cases hq2 : q ∈ List.map (fun i => B.states.length + i) (List.range w)
    · rw [loopMachine_trans_scanR hq1 hq2]
      by_cases hlt : (q - B.states.length) + 1 < w
      · rw [if_pos hlt]; rfl
      · rw [if_neg hlt]; rfl
    · by_cases hq3 : q ∈ List.map (fun i => loopDecOff B w + i) (List.range 5)
      · rw [loopMachine_trans_dec hq1 hq2 hq3, List.length_map]
        exact decrementFromMachine_deterministic 3 (q - loopDecOff B w) s
      · by_cases hq4 : q = loopCheckOff B w
        · rw [loopMachine_trans_check hq1 hq2 hq3 hq4]
          by_cases hs1 : s = 1
          · rw [if_pos hs1]; rfl
          · by_cases hs0 : s = 0
            · rw [if_neg hs1, if_pos hs0]; rfl
            · rw [if_neg hs1, if_neg hs0]; simp
        · by_cases hq5 : q ∈ List.map (fun i => loopScanLOff B w + i) (List.range w)
          · rw [loopMachine_trans_scanL hq1 hq2 hq3 hq4 hq5]
            by_cases hlt : (q - loopScanLOff B w) + 1 < w
            · rw [if_pos hlt]; rfl
            · rw [if_neg hlt]; rfl
          · by_cases hq6 : q = loopAccept B w
            · rw [loopMachine_trans_accept hq1 hq2 hq3 hq4 hq5 hq6]; rfl
            · rw [loopMachine_trans_else hq1 hq2 hq3 hq4 hq5 hq6]; simp


/-- Especificacion de un cuerpo de bucle: sobre una cinta
    work ++ replicate k 1 (work de longitud w), partiendo del
    cabezal 0, termina en <= t pasos de nuevo en el cabezal 0,
    con la cinta f work ++ replicate k 1 y (f work).length = w.
    El contador unario queda intacto. -/
def LoopBody (B : Machine) (w : Nat) (f : List Symbol → List Symbol)
    (t : Nat → Nat → Nat) : Prop :=
  ∀ (work : List Symbol) (k : Nat),
    work.length = w →
    (∀ s ∈ work, s ∈ B.symbols) →
    ∃ T, T ≤ t k work.length ∧ ∃ trace : Nat → Config,
      (trace 0).1 = B.start ∧ (trace 0).2.1 = 0 ∧
      (trace 0).2.2 = work ++ List.replicate k 1 ∧
      (∀ u, u < T → Step B (trace u) (trace (u + 1))) ∧
      (∀ u, u < T → (trace u).1 ≠ B.accept) ∧
      (∀ u, u ≤ T → (trace u).1 < B.states.length) ∧
      (trace T).1 = B.accept ∧ (trace T).2.1 = 0 ∧
      (trace T).2.2 = f work ++ List.replicate k 1 ∧
      (f work).length = w


/-- Un paso del cuerpo B que no acepta se levanta a loopMachine. -/
theorem loopMachine_step_of_step {B : Machine} {w : Nat} {cfg cfg' : Config}
    (hq : cfg.1 ∈ B.states) (hq' : cfg'.1 ≠ B.accept)
    (hstep : Step B cfg cfg') : Step (loopMachine B w) cfg cfg' := by
  obtain ⟨q', s', mv, htr, h1, h2, h3⟩ := hstep
  refine ⟨q', s', mv, ?_, h1, h2, h3⟩
  rw [loopMachine_trans_body hq, List.mem_map]
  refine ⟨(q', s', mv), htr, ?_⟩
  show (if q' = B.accept then
      (if w = 0 then loopDecOff B w else B.states.length, s', mv) else (q', s', mv)) =
    (q', s', mv)
  rw [if_neg (by rw [← h1]; exact hq')]

/-- El paso de aceptacion del cuerpo se redirige al barrido
    (o al decremento si w = 0), conservando el movimiento. -/
theorem loopMachine_step_of_accept {B : Machine} {w : Nat} {cfg cfg' : Config}
    (hq : cfg.1 ∈ B.states) (hacc : cfg'.1 = B.accept)
    (hstep : Step B cfg cfg') :
    Step (loopMachine B w) cfg
      ((if w = 0 then loopDecOff B w else B.states.length), cfg'.2.1, cfg'.2.2) := by
  obtain ⟨q', s', mv, htr, h1, h2, h3⟩ := hstep
  refine ⟨(if w = 0 then loopDecOff B w else B.states.length), s', mv, ?_, rfl, h2, h3⟩
  rw [loopMachine_trans_body hq, List.mem_map]
  refine ⟨(q', s', mv), htr, ?_⟩
  show (if q' = B.accept then
      (if w = 0 then loopDecOff B w else B.states.length, s', mv) else (q', s', mv)) =
    ((if w = 0 then loopDecOff B w else B.states.length), s', mv)
  rw [if_pos (by rw [← h1]; exact hacc)]

/-- Un paso del barrido derecho: desde el estado i (cabezal i)
    al estado i + 1 (cabezal i + 1). -/
theorem loopMachine_step_scanR {B : Machine} {w i : Nat} {tape : List Symbol}
    (hB : B.Valid) (hi : i < w) (hlt : i + 1 < w) (ht : i < tape.length) :
    Step (loopMachine B w) (B.states.length + i, i, tape)
      (B.states.length + (i + 1), i + 1, tape) := by
  have hnot : B.states.length + i ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    simp only [List.length_range] at hmem
    exact absurd (List.mem_range.mp hmem) (by omega)
  refine ⟨ B.states.length + (i + 1), tape.getD i 0, .Right, ?_, rfl, ?_, ?_ ⟩
  · rw [loopMachine_trans_scanR hnot (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
      if_pos (by omega : (B.states.length + i - B.states.length) + 1 < w),
      List.mem_singleton]
    congr 1
    · omega
    all_goals rfl
  · rfl
  · exact (updateTape_tapeAt ht).symm

/-- El paso final del barrido derecho: del estado w - 1 al
    decremento (estado 0), quedando en el cabezal w. -/
theorem loopMachine_step_scanR_end {B : Machine} {w : Nat} {tape : List Symbol}
    (hB : B.Valid) (hw : 1 ≤ w) (ht : w - 1 < tape.length) :
    Step (loopMachine B w) (B.states.length + (w - 1), w - 1, tape)
      (loopDecOff B w, w - 1, tape) := by
  have hnot : B.states.length + (w - 1) ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    simp only [List.length_range] at hmem
    exact absurd (List.mem_range.mp hmem) (by omega)
  refine ⟨ loopDecOff B w, tape.getD (w - 1) 0, .Stay, ?_, rfl, ?_, ?_ ⟩
  · rw [loopMachine_trans_scanR hnot (List.mem_map.mpr ⟨w - 1, List.mem_range.mpr (by omega), rfl⟩),
      if_neg (by omega : ¬ (B.states.length + (w - 1) - B.states.length) + 1 < w),
      List.mem_singleton]
    rfl
  · rfl
  · exact (updateTape_tapeAt ht).symm

/-- Un paso del barrido izquierdo: desde el estado i (cabezal
    w - i) al estado i + 1 (cabezal w - i - 1), o a B.start
    si i + 1 = w. -/
theorem loopMachine_step_scanL {B : Machine} {w i : Nat} {tape : List Symbol}
    (hB : B.Valid) (hi : i < w) (hlt : i + 1 < w) (ht : w - i < tape.length) :
    Step (loopMachine B w) (loopScanLOff B w + i, w - i, tape)
      (loopScanLOff B w + (i + 1), w - i - 1, tape) := by
  have hnot1 : loopScanLOff B w + i ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    have h2 := List.mem_range.mp hmem
    have h3 : loopScanLOff B w = B.states.length + w + 6 := rfl
    omega
  have hnot2 : loopScanLOff B w + i ∉
      List.map (fun i => B.states.length + i) (List.range w) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have : loopScanLOff B w = B.states.length + w + 6 := rfl
    omega
  have hnot3 : loopScanLOff B w + i ∉
      List.map (fun i => loopDecOff B w + i) (List.range 5) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h1 : loopScanLOff B w = B.states.length + w + 6 := rfl
    have h2 : loopDecOff B w = B.states.length + w := rfl
    omega
  have hnot4 : loopScanLOff B w + i ≠ loopCheckOff B w := by
    have h1 : loopScanLOff B w = B.states.length + w + 6 := rfl
    have h2 : loopCheckOff B w = B.states.length + w + 5 := rfl
    omega
  refine ⟨ loopScanLOff B w + (i + 1), tape.getD (w - i) 0, .Left, ?_, rfl, ?_, ?_ ⟩
  · rw [loopMachine_trans_scanL hnot1 hnot2 hnot3 hnot4
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
      if_pos (by
        show (loopScanLOff B w + i - loopScanLOff B w) + 1 < w
        omega), List.mem_singleton]
    congr 1
    · omega
    all_goals rfl
  · rfl
  · exact (updateTape_tapeAt ht).symm

/-- El paso final del barrido izquierdo: del estado w - 1 al
    inicio del cuerpo, quedando en el cabezal 0. -/
theorem loopMachine_step_scanL_end {B : Machine} {w : Nat} {tape : List Symbol}
    (hB : B.Valid) (hw : 1 ≤ w) (ht : 1 < tape.length) :
    Step (loopMachine B w) (loopScanLOff B w + (w - 1), 1, tape)
      (B.start, 0, tape) := by
  have hnot1 : loopScanLOff B w + (w - 1) ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    have h2 := List.mem_range.mp hmem
    have h3 : loopScanLOff B w = B.states.length + w + 6 := rfl
    omega
  have hnot2 : loopScanLOff B w + (w - 1) ∉
      List.map (fun i => B.states.length + i) (List.range w) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have : loopScanLOff B w = B.states.length + w + 6 := rfl
    omega
  have hnot3 : loopScanLOff B w + (w - 1) ∉
      List.map (fun i => loopDecOff B w + i) (List.range 5) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h1 : loopScanLOff B w = B.states.length + w + 6 := rfl
    have h2 : loopDecOff B w = B.states.length + w := rfl
    omega
  have hnot4 : loopScanLOff B w + (w - 1) ≠ loopCheckOff B w := by
    have h1 : loopScanLOff B w = B.states.length + w + 6 := rfl
    have h2 : loopCheckOff B w = B.states.length + w + 5 := rfl
    omega
  refine ⟨ B.start, tape.getD 1 0, .Left, ?_, rfl, ?_, ?_ ⟩
  · rw [loopMachine_trans_scanL hnot1 hnot2 hnot3 hnot4
      (List.mem_map.mpr ⟨w - 1, List.mem_range.mpr (by omega), rfl⟩),
      if_neg (by
        show ¬ (loopScanLOff B w + (w - 1) - loopScanLOff B w) + 1 < w
        omega), List.mem_singleton]
    rfl
  · rfl
  · exact (updateTape_tapeAt ht).symm


theorem loopMachine_step_of_dec {B : Machine} {w d d' : Nat} {p : Nat} {tape : List Symbol} {s' : Symbol} {mv : Move}
    (hB : B.Valid) (hd : d < 5) (hd' : d' ≠ 4)
    (hstep : Step (decrementFromMachine 3) (d, p, tape) (d', moveHead p mv, updateTape tape p s')) :
    Step (loopMachine B w) (loopDecOff B w + d, p, tape)
      (loopDecOff B w + d', moveHead p mv, updateTape tape p s') := by
  obtain ⟨d'', s'', mv', htr, h1, h2, h3⟩ := hstep
  have hnot1 : loopDecOff B w + d ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    have h2' := List.mem_range.mp hmem
    have h3 : loopDecOff B w = B.states.length + w := rfl
    omega
  have hnot2 : loopDecOff B w + d ∉ List.map (fun i => B.states.length + i) (List.range w) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h3 : loopDecOff B w = B.states.length + w := rfl
    omega
  have hqd : loopDecOff B w + d - loopDecOff B w = d := by omega
  refine ⟨loopDecOff B w + d'', s'', mv', ?_, ?_, h2, h3⟩
  · rw [loopMachine_trans_dec hnot1 hnot2 (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩), hqd]
    rw [List.mem_map]
    refine ⟨(d'', s'', mv'), htr, ?_⟩
    show (if d'' = 4 then (loopCheckOff B w, s'', .Stay) else (loopDecOff B w + d'', s'', mv')) =
      (loopDecOff B w + d'', s'', mv')
    rw [if_neg (by rw [← h1]; exact hd')]
  · have h1' : d' = d'' := h1
    show loopDecOff B w + d' = loopDecOff B w + d''
    rw [h1']

theorem loopMachine_step_dec_accept {B : Machine} {w d : Nat} {p : Nat} {tape : List Symbol} {s' : Symbol}
    (hB : B.Valid) (hd : d < 5)
    (hstep : Step (decrementFromMachine 3) (d, p, tape) (4, p, updateTape tape p s')) :
    Step (loopMachine B w) (loopDecOff B w + d, p, tape)
      (loopCheckOff B w, p, updateTape tape p s') := by
  obtain ⟨d'', s'', mv', htr, h1, h2, h3⟩ := hstep
  have hnot1 : loopDecOff B w + d ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    have h2' := List.mem_range.mp hmem
    have h3 : loopDecOff B w = B.states.length + w := rfl
    omega
  have hnot2 : loopDecOff B w + d ∉ List.map (fun i => B.states.length + i) (List.range w) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h3 : loopDecOff B w = B.states.length + w := rfl
    omega
  have hqd : loopDecOff B w + d - loopDecOff B w = d := by omega
  refine ⟨loopCheckOff B w, s'', .Stay, ?_, rfl, ?_, h3⟩
  · rw [loopMachine_trans_dec hnot1 hnot2 (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩), hqd]
    rw [List.mem_map]
    refine ⟨(d'', s'', mv'), htr, ?_⟩
    show (if d'' = 4 then (loopCheckOff B w, s'', .Stay) else (loopDecOff B w + d'', s'', mv')) =
      (loopCheckOff B w, s'', .Stay)
    rw [if_pos (by rw [← h1])]
  · rw [h2]
    rfl

theorem loopMachine_step_check_one {B : Machine} {w : Nat} {tape : List Symbol}
    (hB : B.Valid) (hw : 1 ≤ w) (ht : w < tape.length) (htape : tapeAt tape w = 1) :
    Step (loopMachine B w) (loopCheckOff B w, w, tape)
      (loopScanLOff B w, w, tape) := by
  have hnot1 : loopCheckOff B w ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    have h2' := List.mem_range.mp hmem
    have h3 : loopCheckOff B w = B.states.length + w + 5 := rfl
    omega
  have hnot2 : loopCheckOff B w ∉ List.map (fun i => B.states.length + i) (List.range w) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h3 : loopCheckOff B w = B.states.length + w + 5 := rfl
    omega
  have hnot3 : loopCheckOff B w ∉ List.map (fun i => loopDecOff B w + i) (List.range 5) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h3 : loopCheckOff B w = B.states.length + w + 5 := rfl
    have h4 : loopDecOff B w = B.states.length + w := rfl
    omega
  refine ⟨loopScanLOff B w, tapeAt tape w, .Stay, ?_, rfl, rfl, ?_⟩
  · rw [loopMachine_trans_check hnot1 hnot2 hnot3 rfl, if_pos htape, if_neg (by omega : ¬ w = 0),
      List.mem_singleton]
  · exact (updateTape_tapeAt ht).symm

theorem loopMachine_step_check_zero {B : Machine} {w : Nat} {tape : List Symbol}
    (hB : B.Valid) (ht : w < tape.length) (htape : tapeAt tape w = 0) :
    Step (loopMachine B w) (loopCheckOff B w, w, tape)
      (loopAccept B w, w, tape) := by
  have hnot1 : loopCheckOff B w ∉ B.states := by
    intro hmem
    rw [hB.2.2.2.1] at hmem
    have h2' := List.mem_range.mp hmem
    have h3 : loopCheckOff B w = B.states.length + w + 5 := rfl
    omega
  have hnot2 : loopCheckOff B w ∉ List.map (fun i => B.states.length + i) (List.range w) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h3 : loopCheckOff B w = B.states.length + w + 5 := rfl
    omega
  have hnot3 : loopCheckOff B w ∉ List.map (fun i => loopDecOff B w + i) (List.range 5) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    have h3 : loopCheckOff B w = B.states.length + w + 5 := rfl
    have h4 : loopDecOff B w = B.states.length + w := rfl
    omega
  refine ⟨loopAccept B w, tapeAt tape w, .Stay, ?_, rfl, rfl, ?_⟩
  · rw [loopMachine_trans_check hnot1 hnot2 hnot3 rfl, if_neg (by rw [htape]; decide),
      if_pos htape, List.mem_singleton]
  · exact (updateTape_tapeAt ht).symm

end PvsNP
