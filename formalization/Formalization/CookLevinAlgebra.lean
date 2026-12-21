-- CookLevinAlgebra: capa de abstraccion sobre las primitivas de
-- CookLevinSimulation. En vez de construir la maquina que computa
-- encode de una pieza, se fija una interfaz de especificacion
-- (ComputesInSteps) y se prueban una vez los lemas de algebra de
-- composicion: cada primitiva cumple la interfaz con su cota ya
-- demostrada, y composeMachine la preserva sumando cotas y
-- componiendo transformaciones de cinta. El capstone (encode en
-- tiempo polinomico por una maquina) pasa a ser algebra: el tamano
-- de la salida lo cierra encodeWork_le_pow / encode_length_le_pow
-- y el tiempo lo cierra esta composicion. Sin Mathlib.

import Formalization.CookLevinSimulation

namespace PvsNP

/-- Escribir al final de la lista anexa un simbolo. -/
theorem updateTape_length_end {l : List Symbol} {s : Nat} :
    updateTape l l.length s = l ++ [s] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons]
    rw [show updateTape (a :: as) (as.length + 1) s = a :: updateTape as as.length s from rfl, ih]
    rfl

/-- Escribir en una posicion interior no cambia la longitud. -/
theorem updateTape_length_of_lt {l : List Symbol} {p s : Nat} (h : p < l.length) :
    (updateTape l p s).length = l.length := by
  induction l generalizing p with
  | nil => simp at h
  | cons a as ih =>
    cases p with
    | zero =>
      show (s :: as).length = (a :: as).length
      rw [List.length_cons, List.length_cons]
    | succ p =>
      have hp : p < as.length := by simpa using h
      show (a :: updateTape as p s).length = (a :: as).length
      rw [List.length_cons, List.length_cons, ih hp]

/-- Interfaz de especificacion para primitivas de maquina:
    desde una configuracion inicial con cabezal h0 (<= longitud de
    la cinta) sobre una cinta admisible P input, la maquina alcanza
    en a lo sumo t h0 input.length pasos una configuracion de
    aceptacion con cabezal h h0 input.length y cinta f h0 input de
    longitud exacta lb h0 input.length, sin aceptar antes y sin
    salir de sus estados. P restringe las cintas admisibles (p. ej.
    appendMachine solo escanea bien si todos los simboles son > 0).
    La cota t y la longitud lb dependen de h0 y de la longitud de
    entrada, no de la cinta misma: eso es lo que hace componible
    la interfaz (la longitud de la salida de una primitiva alimenta
    la cota de la siguiente). -/
def ComputesInSteps (P : List Symbol → Prop) (M : Machine)
    (f : Nat → List Symbol → List Symbol) (h : Nat → Nat → Nat)
    (lb : Nat → Nat → Nat) (t : Nat → Nat → Nat) : Prop :=
  ∀ (input : List Symbol), P input → ∀ (h0 : Nat), h0 ≤ input.length →
    ∃ T, T ≤ t h0 input.length ∧ ∃ trace : Nat → Config,
      (trace 0).1 = M.start ∧ (trace 0).2.1 = h0 ∧ (trace 0).2.2 = input ∧
      (∀ u, u < T → Step M (trace u) (trace (u + 1))) ∧
      (∀ u, u < T → (trace u).1 ≠ M.accept) ∧
      (∀ u, u ≤ T → (trace u).1 < M.states.length) ∧
      (trace T).1 = M.accept ∧ (trace T).2.1 = h h0 input.length ∧
      (trace T).2.2 = f h0 input ∧ (f h0 input).length = lb h0 input.length


/-- Composicion de trazas desde un cabezal inicial arbitrario h0
    (generalizacion de composeMachine_acceptingTrace a forma de
    componentes, como appendFrom_trace_components). Los pasos se
    delegan en composeTrace_steps, que no depende del cabezal
    inicial; lo nuevo es la no-aceptacion prematura y la cota de
    estados en el paso de traspaso. -/
theorem composeMachine_trace_components {M1 M2 : Machine} {input : List Symbol}
    {trace1 trace2 : Nat → Config} {T1 T2 h0 : Nat}
    (h1valid : M1.Valid) (h2valid : M2.Valid)
    (h1start : (trace1 0).1 = M1.start) (h1head : (trace1 0).2.1 = h0)
    (h1tape : (trace1 0).2.2 = input)
    (h1steps : ∀ u, u < T1 → Step M1 (trace1 u) (trace1 (u + 1)))
    (h1noearly : ∀ u, u < T1 → (trace1 u).1 ≠ M1.accept)
    (h1state : ∀ u, u ≤ T1 → (trace1 u).1 < M1.states.length)
    (h1accept : (trace1 T1).1 = M1.accept)
    (h2start : (trace2 0).1 = M2.start) (h2head : (trace2 0).2.1 = (trace1 T1).2.1)
    (h2tape : (trace2 0).2.2 =
      updateTape (trace1 T1).2.2 (trace1 T1).2.1 (tapeAt (trace1 T1).2.2 (trace1 T1).2.1))
    (h2steps : ∀ u, u < T2 → Step M2 (trace2 u) (trace2 (u + 1)))
    (h2noearly : ∀ u, u < T2 → (trace2 u).1 ≠ M2.accept)
    (h2state : ∀ u, u ≤ T2 → (trace2 u).1 < M2.states.length)
    (h2accept : (trace2 T2).1 = M2.accept) :
    (composeTrace M1 M2 trace1 trace2 T1 0).1 = (composeMachine M1 M2).start ∧
    (composeTrace M1 M2 trace1 trace2 T1 0).2.1 = h0 ∧
    (composeTrace M1 M2 trace1 trace2 T1 0).2.2 = input ∧
    (∀ u, u < T1 + 1 + T2 → Step (composeMachine M1 M2)
      (composeTrace M1 M2 trace1 trace2 T1 u)
      (composeTrace M1 M2 trace1 trace2 T1 (u + 1))) ∧
    (∀ u, u < T1 + 1 + T2 → (composeTrace M1 M2 trace1 trace2 T1 u).1 ≠
      (composeMachine M1 M2).accept) ∧
    (∀ u, u ≤ T1 + 1 + T2 → (composeTrace M1 M2 trace1 trace2 T1 u).1 <
      (composeMachine M1 M2).states.length) ∧
    (composeTrace M1 M2 trace1 trace2 T1 (T1 + 1 + T2)).1 =
      (composeMachine M1 M2).accept := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [composeTrace_eq_of_le (Nat.zero_le _)]; exact h1start
  · rw [composeTrace_eq_of_le (Nat.zero_le _)]; exact h1head
  · rw [composeTrace_eq_of_le (Nat.zero_le _)]; exact h1tape
  · exact composeTrace_steps h1valid h1steps h1accept h1noearly h1state
      h2start h2head h2tape h2steps
  · intro u hu hcon
    rcases Nat.lt_or_ge u T1 with hlt | hge
    · rw [composeTrace_eq_of_le (Nat.le_of_lt hlt)] at hcon
      have hlt1 := h1state u (Nat.le_of_lt hlt)
      simp only [composeMachine] at hcon
      omega
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · rw [composeTrace_eq_of_le (Nat.le_refl _)] at hcon
        have hacc_lt : M1.accept < M1.states.length :=
          List.mem_range.mp (h1valid.2.2.2.1 ▸ h1valid.2.1)
        simp only [composeMachine] at hcon
        omega
      · rcases (by omega : u = T1 + 1 ∨ T1 + 1 < u) with rfl | hgt2
        · rw [composeTrace_eq_handoff] at hcon
          simp only [composeMachine] at hcon
          have h2ne : M2.start ≠ M2.accept := by
            have hT2 : 0 < T2 := by omega
            have hne := h2noearly 0 hT2
            rw [h2start] at hne
            exact hne
          omega
        · rw [composeTrace_eq_of_gt hgt2] at hcon
          simp only [composeMachine] at hcon
          have hv : u - T1 - 1 < T2 := by omega
          exact h2noearly (u - T1 - 1) hv (by omega)
  · intro u hu
    rw [composeMachine_states_length]
    rcases Nat.lt_or_ge u T1 with hlt | hge
    · rw [composeTrace_eq_of_le (Nat.le_of_lt hlt)]
      have := h1state u (Nat.le_of_lt hlt)
      omega
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · rw [composeTrace_eq_of_le (Nat.le_refl _)]
        have := h1state T1 (Nat.le_refl _)
        omega
      · rcases (by omega : u = T1 + 1 ∨ T1 + 1 < u) with rfl | hgt2
        · rw [composeTrace_eq_handoff]
          have h2lt : M2.start < M2.states.length := by
            have hlt := h2state 0 (Nat.zero_le _)
            rw [h2start] at hlt
            exact hlt
          omega
        · rw [composeTrace_eq_of_gt hgt2]
          have hv : u - T1 - 1 ≤ T2 := by omega
          have := h2state (u - T1 - 1) hv
          omega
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


namespace ComputesInSteps

/-- composeMachine preserva ComputesInSteps: la transformacion de
    cinta es f2 compuesta con f1 (con el cabezal final de la primera
    alimentando a la segunda), la cota de pasos es la suma mas el
    paso de traspaso, y la longitud exacta de la salida se compone
    igual. Se exigen: la salida de la primera es admisible para la
    segunda (hdom), el cabezal final de la primera queda estrictamente
    dentro de su cinta (hh1, para que el traspaso reescriba el simbolo
    leido sin anexar un blanco), y validez de ambas maquinas. -/
theorem compose {P1 P2 : List Symbol → Prop}
    {M1 M2 : Machine} {f1 h1 lb1 t1} {f2 h2 lb2 t2}
    (hdom : ∀ (input : List Symbol) (h0 : Nat), h0 ≤ input.length →
      P1 input → P2 (f1 h0 input))
    (hh1 : ∀ (input : List Symbol) (h0 : Nat), h0 ≤ input.length →
      h1 h0 input.length < (f1 h0 input).length)
    (h1valid : M1.Valid) (h2valid : M2.Valid)
    (spec1 : ComputesInSteps P1 M1 f1 h1 lb1 t1)
    (spec2 : ComputesInSteps P2 M2 f2 h2 lb2 t2) :
    ComputesInSteps P1 (composeMachine M1 M2)
      (fun h0 input => f2 (h1 h0 input.length) (f1 h0 input))
      (fun h0 len => h2 (h1 h0 len) (lb1 h0 len))
      (fun h0 len => lb2 (h1 h0 len) (lb1 h0 len))
      (fun h0 len => t1 h0 len + 1 + t2 (h1 h0 len) (lb1 h0 len)) := by
  intro input hPin h0 h0le
  obtain ⟨T1, hT1, trace1, hs1, hh1c, htape1, hsteps1, hno1, hstate1,
    hacc1, hhead1, hfinal1, hlen1⟩ := spec1 input hPin h0 h0le
  obtain ⟨T2, hT2, trace2, hs2, hh2c, htape2, hsteps2, hno2, hstate2,
    hacc2, hhead2, hfinal2, hlen2⟩ :=
    spec2 (f1 h0 input) (hdom input h0 h0le hPin) (h1 h0 input.length)
      (Nat.le_of_lt (hh1 input h0 h0le))
  rw [hlen1] at hT2
  have hhead2' : (trace2 0).2.1 = (trace1 T1).2.1 := by rw [hh2c, hhead1]
  have htape2' : (trace2 0).2.2 =
      updateTape (trace1 T1).2.2 (trace1 T1).2.1 (tapeAt (trace1 T1).2.2 (trace1 T1).2.1) := by
    rw [htape2, hfinal1, hhead1]
    exact (updateTape_tapeAt (hh1 input h0 h0le)).symm
  have hc := composeMachine_trace_components h1valid h2valid hs1 hh1c htape1
    hsteps1 hno1 hstate1 hacc1 hs2 hhead2' htape2' hsteps2 hno2 hstate2 hacc2
  refine ⟨T1 + 1 + T2,
    (by show T1 + 1 + T2 ≤ t1 h0 input.length + 1 +
      t2 (h1 h0 input.length) (lb1 h0 input.length); omega),
    composeTrace M1 M2 trace1 trace2 T1, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2.1
  · exact hc.2.2.2.2.2.1
  · exact hc.2.2.2.2.2.2
  · cases T2 with
    | zero =>
      rw [composeTrace_eq_handoff]
      show (trace1 T1).2.1 = h2 (h1 h0 input.length) (lb1 h0 input.length)
      rw [← hhead2', hhead2, hlen1]
    | succ T2 =>
      rw [composeTrace_eq_of_gt (by omega : T1 + 1 < T1 + 1 + (T2 + 1))]
      rw [show T1 + 1 + (T2 + 1) - T1 - 1 = T2 + 1 from by omega]
      show (trace2 (T2 + 1)).2.1 = h2 (h1 h0 input.length) (lb1 h0 input.length)
      rw [hhead2, hlen1]
  · cases T2 with
    | zero =>
      rw [composeTrace_eq_handoff]
      exact hfinal2
    | succ T2 =>
      rw [composeTrace_eq_of_gt (by omega : T1 + 1 < T1 + 1 + (T2 + 1))]
      rw [show T1 + 1 + (T2 + 1) - T1 - 1 = T2 + 1 from by omega]
      exact hfinal2
  · rw [hlen2, hlen1]

end ComputesInSteps


/-- Escribir en la posicion igual a la longitud anexa un simbolo. -/
theorem updateTape_eq_append_of_length {l : List Symbol} {p s : Nat} (h : p = l.length) :
    updateTape l p s = l ++ [s] := by
  rw [h]
  exact updateTape_length_end

/-- Longitud exacta de la cinta final de writeListMachine: si la
    posicion de aceptacion queda dentro de la entrada, la longitud
    no cambia; si no, se anexa un blanco. -/
theorem writeListTraceOn_final_length {input xs : List Symbol} {h0 : Nat}
    (h0le : h0 ≤ input.length) :
    (updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
      (h0 + xs.length)
      (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
        (h0 + xs.length))).length =
      if h0 + xs.length < input.length then input.length else h0 + xs.length + 1 := by
  by_cases hlt : h0 + xs.length < input.length
  · rw [if_pos hlt]
    have hlen : (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input).length =
        input.length := by
      rw [List.length_append, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left h0le]
      omega
    rw [← hlen]
    exact updateTape_length_of_lt (by rw [hlen]; exact hlt)
  · rw [if_neg hlt]
    have hge : input.length ≤ h0 + xs.length := Nat.le_of_not_lt hlt
    have hlen : (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input).length =
        h0 + xs.length := by
      rw [List.length_append, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left h0le]
      omega
    have hupd : updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
        (h0 + xs.length)
        (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
          (h0 + xs.length)) =
        (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input) ++
          [tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
            (h0 + xs.length)] :=
      updateTape_eq_append_of_length hlen.symm
    rw [hupd, List.length_append, hlen]
    rfl

/-- writeListMachine cumple ComputesInSteps para cualquier cinta
    inicial: escribe xs en h0 + xs.length pasos, dejando el prefijo
    y el resto de la cinta intactos. -/
theorem writeListMachine_computesInSteps {xs : List Symbol} {L : Nat}
    (hxs : ∀ x ∈ xs, x < L) (hL : 1 ≤ L) :
    ComputesInSteps (fun _ => True) (writeListMachine xs L)
      (fun h0 input => updateTape (List.take h0 input ++ xs ++
        List.drop (h0 + xs.length) input) (h0 + xs.length)
        (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
          (h0 + xs.length)))
      (fun h0 _ => h0 + xs.length)
      (fun h0 len => if h0 + xs.length < len then len else h0 + xs.length + 1)
      (fun _ _ => xs.length + 1) := by
  intro input _ h0 h0le
  have hc := writeListOn_trace_components (input := input) (xs := xs) (L := L)
    (h0 := h0) h0le
  refine ⟨xs.length + 1, Nat.le_refl _, writeListTraceOn input xs h0, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.1
  · exact hc.2.1
  · rw [writeListTraceOn_eq_of_le (Nat.zero_le _)]
    simp [List.take_zero, Nat.add_zero, List.take_append_drop]
  · exact hc.2.2.2.1
  · intro u hu
    rw [writeListTraceOn_eq_of_le (by omega : u ≤ xs.length)]
    show u ≠ xs.length + 1
    omega
  · intro u hu
    rcases Nat.lt_or_ge u (xs.length + 1) with hlt | hge
    · rw [writeListTraceOn_eq_of_le (by omega : u ≤ xs.length)]
      show u < (List.range (xs.length + 2)).length
      rw [List.length_range]; omega
    · have hte : u = xs.length + 1 := by omega
      rw [hte, writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
      show xs.length + 1 < (List.range (xs.length + 2)).length
      rw [List.length_range]; omega
  · rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]; rfl
  · rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
  · rw [writeListTraceOn_eq_of_lt (Nat.lt_succ_self _)]
  · show (updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
      (h0 + xs.length)
      (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
        (h0 + xs.length))).length =
      if h0 + xs.length < input.length then input.length else h0 + xs.length + 1
    exact writeListTraceOn_final_length h0le


/-- appendMachine cumple ComputesInSteps sobre cintas cuyos
    simboles son todos > 0 y < L (sin blancos en el escaneo):
    anexa c al final en input.length - h0 + 1 pasos. -/
theorem appendMachine_computesInSteps {L c : Nat} (hL : 1 ≤ L)
    (hc0 : 0 < c) (hc : c < L) :
    ComputesInSteps (fun input => ∀ s ∈ input, 0 < s ∧ s < L)
      (appendMachine L c)
      (fun _ input => updateTape input input.length c)
      (fun _ len => len)
      (fun _ len => len + 1)
      (fun h0 len => len - h0 + 1) := by
  intro input hin h0 h0le
  have hc' := appendFrom_trace_components (input := input) (L := L) (c := c)
    (h0 := h0) h0le hin
  refine ⟨input.length - h0 + 1, Nat.le_refl _, appendTraceFrom input c h0, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc'.1
  · exact hc'.2.1
  · rw [appendTraceFrom_eq_of_le (by omega : h0 + 0 ≤ input.length)]
  · exact hc'.2.2.2.1
  · intro u hu
    rw [appendTraceFrom_eq_of_le (by omega : h0 + u ≤ input.length)]
    show (0 : Nat) ≠ 1
    omega
  · intro u hu
    rcases Nat.lt_or_ge u (input.length - h0 + 1) with hlt | hge
    · rw [appendTraceFrom_eq_of_le (by omega : h0 + u ≤ input.length)]
      show (0 : Nat) < (appendMachine L c).states.length
      simp [appendMachine]
    · have hte : u = input.length - h0 + 1 := by omega
      rw [hte, appendTraceFrom_eq_of_lt
        (by omega : input.length < h0 + (input.length - h0 + 1))]
      show (1 : Nat) < (appendMachine L c).states.length
      simp [appendMachine]
  · rw [appendTraceFrom_eq_of_lt
      (by omega : input.length < h0 + (input.length - h0 + 1))]; rfl
  · rw [appendTraceFrom_eq_of_lt
      (by omega : input.length < h0 + (input.length - h0 + 1))]
  · rw [appendTraceFrom_eq_of_lt
      (by omega : input.length < h0 + (input.length - h0 + 1))]
  · simp [updateTape_length_end]

/-- Demo del algebra: componer dos escrituras de listas produce
    una especificacion ComputesInSteps con cabezal final
    h0 + xs.length + ys.length y cota de pasos independiente de
    la longitud de la entrada (constante en xs y ys). La transformacion
    de cinta y la longitud exacta son las compuestas por
    ComputesInSteps.compose. -/
theorem writeListConcat_computesInSteps {xs ys : List Symbol} {L : Nat}
    (hxs : ∀ x ∈ xs, x < L) (hys : ∀ y ∈ ys, y < L) (hL : 1 ≤ L) :
    ∃ f h lb t, ComputesInSteps (fun _ => True)
        (composeMachine (writeListMachine xs L) (writeListMachine ys L))
        f h lb t ∧
      (∀ h0 len, h h0 len = h0 + xs.length + ys.length) ∧
      (∀ h0 len, t h0 len = (xs.length + 1) + 1 + (ys.length + 1)) := by
  have hh1 : ∀ (input : List Symbol) (h0 : Nat), h0 ≤ input.length →
      (fun h0' _ => h0' + xs.length) h0 input.length <
        (updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
          (h0 + xs.length)
          (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
            (h0 + xs.length))).length := by
    intro input h0 h0le
    show h0 + xs.length <
      (updateTape (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
        (h0 + xs.length)
        (tapeAt (List.take h0 input ++ xs ++ List.drop (h0 + xs.length) input)
          (h0 + xs.length))).length
    rw [writeListTraceOn_final_length h0le]
    by_cases hlt : h0 + xs.length < input.length
    · rw [if_pos hlt]; exact hlt
    · rw [if_neg hlt]; omega
  have hc := ComputesInSteps.compose
    (M1 := writeListMachine xs L) (M2 := writeListMachine ys L)
    (P1 := fun _ => True) (P2 := fun _ => True)
    (fun _ _ _ _ => trivial) hh1
    (writeListMachine_valid hxs hL) (writeListMachine_valid hys hL)
    (writeListMachine_computesInSteps hxs hL)
    (writeListMachine_computesInSteps hys hL)
  exact ⟨_, _, _, _, hc, fun h0 len => rfl, fun h0 len => rfl⟩


/-- Codificacion de un literal (v, b) como simbolo de cinta:
    2 * v + (1 si b) + 1. Es inyectiva y positiva, lo que permite
    escaneer la salida de encode con las primitivas que exigen
    simboles > 0 (appendMachine, scanRightMachine). -/
def litSym (lit : Lit) : Nat := 2 * lit.1 + (if lit.2 then 1 else 0) + 1

theorem litSym_pos (lit : Lit) : 0 < litSym lit := by
  obtain ⟨v, b⟩ := lit
  cases b <;> simp [litSym]

theorem litSym_inj {a b : Lit} (h : litSym a = litSym b) : a = b := by
  obtain ⟨v₁, b₁⟩ := a
  obtain ⟨v₂, b₂⟩ := b
  have hv : v₁ = v₂ := by
    unfold litSym at h
    cases b₁ <;> cases b₂ <;> simp at h <;> omega
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> (try rfl) <;> (exfalso; simp [litSym] at h; omega)
  rw [hv, hb]

/-- encode como lista de simbolos con separadores: cada clausula
    se codifica con litSym y se cierra con un blanco 0. Los
    separadores son necesarios para la fidelidad: sin ellos,
    [[a, b]] y [[a], [b]] tendrian la misma serializacion plana.
    La longitud es la suma de las longitudes de las clausulas mas
    una por clausula (el separador). -/
def encodeSym (M : Machine) (input : List Symbol) (T : Nat) : List Symbol :=
  (encode M input T).flatMap (fun clause => clause.map litSym ++ [0])

theorem encodeSym_length {M : Machine} {input : List Symbol} {T : Nat} :
    (encodeSym M input T).length =
      ((encode M input T).map (fun cl => cl.length + 1)).sum := by
  simp [encodeSym, List.length_flatMap, List.length_append, List.length_map]

/-- Todo simbolo de encodeSym es un separador 0 o la imagen de un
    literal por litSym (en particular, los no separadores son > 0). -/
theorem encodeSym_mem {M : Machine} {input : List Symbol} {T : Nat}
    (s : Symbol) (hs : s ∈ encodeSym M input T) :
    s = 0 ∨ ∃ lit, litSym lit = s := by
  simp only [encodeSym, List.mem_flatMap, List.mem_append, List.mem_singleton,
    List.mem_map] at hs
  obtain ⟨clause, _hcl, hs⟩ := hs
  rcases hs with ⟨lit, _hlit, hs⟩ | hs
  · exact Or.inr ⟨lit, hs⟩
  · exact Or.inl hs


/-- Traza de scanRightMachine desde un cabezal inicial h0: escanea
    hasta el final de la cinta y acepta escribiendo de vuelta el
    blanco en la posicion input.length. -/
def scanTraceFrom (input : List Symbol) (h0 t : Nat) : Config :=
  if h0 + t ≤ input.length then (0, h0 + t, input)
  else (1, input.length, updateTape input input.length 0)

theorem scanTraceFrom_eq_of_le {input : List Symbol} {h0 t : Nat}
    (h : h0 + t ≤ input.length) :
    scanTraceFrom input h0 t = (0, h0 + t, input) := by
  simp [scanTraceFrom, h]

theorem scanTraceFrom_eq_of_lt {input : List Symbol} {h0 t : Nat}
    (h : input.length < h0 + t) :
    scanTraceFrom input h0 t = (1, input.length, updateTape input input.length 0) := by
  simp [scanTraceFrom, Nat.not_le.mpr h]

theorem scanFrom_step_of_lt {input : List Symbol} {L h0 t : Nat}
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) (h : h0 + t < input.length) :
    Step (scanRightMachine L) (scanTraceFrom input h0 t)
      (scanTraceFrom input h0 (t + 1)) := by
  rw [scanTraceFrom_eq_of_le (Nat.le_of_lt h), scanTraceFrom_eq_of_le (by omega)]
  have hmem : tapeAt input (h0 + t) ∈ input := tapeAt_mem h
  have hlt : 0 < tapeAt input (h0 + t) ∧ tapeAt input (h0 + t) < L := hin _ hmem
  refine ⟨0, tapeAt input (h0 + t), .Right, ?_, rfl, rfl, ?_⟩
  · have htrans : (scanRightMachine L).trans 0 (tapeAt input (h0 + t)) =
        [(0, tapeAt input (h0 + t), Move.Right)] := by
      unfold scanRightMachine
      simp [hlt.1.ne', hlt.2]
    rw [htrans]
    exact List.mem_singleton_self _
  · show input = updateTape input (h0 + t) (tapeAt input (h0 + t))
    exact (updateTape_tapeAt h).symm

theorem scanFrom_step_length {input : List Symbol} {L h0 : Nat}
    (h0le : h0 ≤ input.length) :
    Step (scanRightMachine L) (scanTraceFrom input h0 (input.length - h0))
      (scanTraceFrom input h0 (input.length - h0 + 1)) := by
  have hle : h0 + (input.length - h0) = input.length := by omega
  have hlt : input.length < h0 + (input.length - h0 + 1) := by omega
  rw [show scanTraceFrom input h0 (input.length - h0) = (0, input.length, input) by
      rw [scanTraceFrom_eq_of_le (by omega), hle],
    scanTraceFrom_eq_of_lt hlt]
  refine ⟨1, 0, .Stay, ?_, rfl, rfl, rfl⟩
  have htrans : (scanRightMachine L).trans 0 (tapeAt input input.length) =
      [(1, 0, Move.Stay)] := by
    unfold scanRightMachine
    rw [tapeAt_length]
    simp
  rw [htrans]
  exact List.mem_singleton_self _

/-- Componentes de la traza de scanRightMachine desde cualquier
    cabezal h0 <= input.length, sobre cintas sin blancos. -/
theorem scanFrom_trace_components {input : List Symbol} {L h0 : Nat}
    (h0le : h0 ≤ input.length)
    (hin : ∀ s ∈ input, 0 < s ∧ s < L) :
    (scanTraceFrom input h0 0).1 = (scanRightMachine L).start ∧
    (scanTraceFrom input h0 0).2.1 = h0 ∧
    (scanTraceFrom input h0 0).2.2 = input ∧
    (∀ t, t < input.length - h0 + 1 →
      Step (scanRightMachine L) (scanTraceFrom input h0 t)
        (scanTraceFrom input h0 (t + 1))) ∧
    (∀ t, t < input.length - h0 + 1 → (scanTraceFrom input h0 t).1 ≠
      (scanRightMachine L).accept) ∧
    (∀ t, t ≤ input.length - h0 + 1 → (scanTraceFrom input h0 t).1 <
      (scanRightMachine L).states.length) ∧
    (scanTraceFrom input h0 (input.length - h0 + 1)).1 =
      (scanRightMachine L).accept := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scanTraceFrom_eq_of_le (by omega)]; rfl
  · rw [scanTraceFrom_eq_of_le (by omega)]; simp
  · rw [scanTraceFrom_eq_of_le (by omega)]
  · intro t ht
    rcases Nat.lt_or_ge (h0 + t) input.length with hlt | hge
    · exact scanFrom_step_of_lt hin hlt
    · have hte : t = input.length - h0 := by omega
      rw [hte]
      exact scanFrom_step_length h0le
  · intro t ht
    rw [scanTraceFrom_eq_of_le (by omega : h0 + t ≤ input.length)]
    show (0 : Nat) ≠ 1
    omega
  · intro t ht
    rcases (by omega : t ≤ input.length - h0 ∨ t = input.length - h0 + 1) with hle | hte
    · rw [scanTraceFrom_eq_of_le (by omega : h0 + t ≤ input.length)]
      show (0 : Nat) < (scanRightMachine L).states.length
      simp [scanRightMachine]
    · rw [hte, scanTraceFrom_eq_of_lt
        (by omega : input.length < h0 + (input.length - h0 + 1))]
      show (1 : Nat) < (scanRightMachine L).states.length
      simp [scanRightMachine]
  · rw [scanTraceFrom_eq_of_lt
      (by omega : input.length < h0 + (input.length - h0 + 1))]; rfl

/-- scanRightMachine cumple ComputesInSteps sobre cintas sin
    blancos: escanea hasta el final y anexa un blanco. -/
theorem scanRightMachine_computesInSteps {L : Nat} (hL : 1 ≤ L) :
    ComputesInSteps (fun input => ∀ s ∈ input, 0 < s ∧ s < L)
      (scanRightMachine L)
      (fun _ input => updateTape input input.length 0)
      (fun _ len => len)
      (fun _ len => len + 1)
      (fun h0 len => len - h0 + 1) := by
  intro input hin h0 h0le
  have hc := scanFrom_trace_components (input := input) (L := L) (h0 := h0) h0le hin
  refine ⟨input.length - h0 + 1, Nat.le_refl _, scanTraceFrom input h0, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2.1
  · exact hc.2.2.2.2.2.1
  · exact hc.2.2.2.2.2.2
  · rw [scanTraceFrom_eq_of_lt
      (by omega : input.length < h0 + (input.length - h0 + 1))]
  · rw [scanTraceFrom_eq_of_lt
      (by omega : input.length < h0 + (input.length - h0 + 1))]
  · simp [updateTape_length_end]


/-- checkTransitionMachine como decisor: no es una funcion de
    cinta (ComputesInSteps) sino un verificador de una entrada
    codificada [q', s', moveCode mv, 0]. Acepta en 4 pasos si y solo
    si la transicion lleva el cabezal de p a p'. La completitud es
    checkTransition_acceptingTrace y la sonoridad es
    checkTransition_sound (que fuerza las cuatro lecturas). -/
theorem checkTransition_decides {q' s' p p' : Nat} {mv : Move} :
    AcceptingTrace (checkTransitionMachine q' s' p p') [q', s', moveCode mv, 0] 4 ↔
      moveHead p mv = p' := by
  constructor
  · intro h
    have hsound := checkTransition_sound h
    have h2 : tapeAt [q', s', moveCode mv, 0] 2 = moveCode mv := rfl
    rw [h2, moveOfCode_moveCode] at hsound
    exact hsound.2.2.1
  · intro h
    exact checkTransition_acceptingTrace h


/-- La cota de pasos que produce ComputesInSteps.compose,
    t1 h0 len + 1 + t2 (h1 h0 len) (lb1 h0 len), es PolyTimeBound2
    si t1, t2 y lb1 lo son: la uniformidad de PolyTimeBound2 en el
    primer argumento hace innecesario acotar h1, y lb1 alimenta el
    segundo argumento de t2. Es la pieza que permite colapsar la
    cota de las 8 familias con los lemas de MachineTimeDefs. -/
theorem ComputesInSteps.compose_polyTimeBound2 {h1 t1 t2 lb1 : Nat → Nat → Nat}
    (ht1 : PolyTimeBound2 t1) (ht2 : PolyTimeBound2 t2)
    (hlb1 : PolyTimeBound2 lb1) :
    ∃ C k, ∀ h0 len,
      t1 h0 len + 1 + t2 (h1 h0 len) (lb1 h0 len) ≤ C * (len + 1) ^ k := by
  obtain ⟨C1, k1, ht1⟩ := ht1
  obtain ⟨C2, k2, ht2⟩ := ht2
  obtain ⟨Cb, kb, hlb1⟩ := hlb1
  refine ⟨C1 + 1 + C2 * (Cb + 1) ^ k2, max k1 (kb * k2), fun h0 len => ?_⟩
  have hp1 : (len + 1) ^ k1 ≤ (len + 1) ^ (max k1 (kb * k2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hp2 : (len + 1) ^ (kb * k2) ≤ (len + 1) ^ (max k1 (kb * k2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hpow0 : (1 : Nat) ≤ (len + 1) ^ (max k1 (kb * k2)) :=
    Nat.one_le_pow _ _ (by omega)
  have hpow : (lb1 h0 len + 1) ^ k2 ≤ (Cb + 1) ^ k2 * (len + 1) ^ (kb * k2) :=
    pow_le_pow_of_le_add_one (a := lb1 h0 len + 1) (C := Cb) (n := len) (k := kb)
      (k1 := k2) (by have := hlb1 h0 len; omega)
  have ht2' : t2 (h1 h0 len) (lb1 h0 len) ≤
      C2 * ((Cb + 1) ^ k2 * (len + 1) ^ (kb * k2)) :=
    Nat.le_trans (ht2 (h1 h0 len) (lb1 h0 len))
      (Nat.mul_le_mul (Nat.le_refl C2) hpow)
  calc t1 h0 len + 1 + t2 (h1 h0 len) (lb1 h0 len)
      ≤ C1 * (len + 1) ^ k1 + 1 + C2 * ((Cb + 1) ^ k2 * (len + 1) ^ (kb * k2)) :=
        Nat.add_le_add (Nat.add_le_add (ht1 h0 len) (Nat.le_refl 1)) ht2'
    _ ≤ C1 * (len + 1) ^ (max k1 (kb * k2)) + 1 * (len + 1) ^ (max k1 (kb * k2)) +
        (C2 * (Cb + 1) ^ k2) * (len + 1) ^ (max k1 (kb * k2)) := by
        apply Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · exact Nat.mul_le_mul (Nat.le_refl C1) hp1
        · rw [Nat.one_mul]; exact hpow0
        · have hrew : C2 * ((Cb + 1) ^ k2 * (len + 1) ^ (kb * k2)) =
              (C2 * (Cb + 1) ^ k2) * (len + 1) ^ (kb * k2) := by ac_rfl
          rw [hrew]
          exact Nat.mul_le_mul (Nat.le_refl _) hp2
    _ = (C1 + 1 + C2 * (Cb + 1) ^ k2) * (len + 1) ^ (max k1 (kb * k2)) := by
        simp only [Nat.add_mul]


/-- Decodificacion de un simbolo a literal: el inverso parcial de
    litSym (el 0 es el separador y no decodifica). -/
def litOfSym (n : Nat) : Option Lit :=
  if n = 0 then none else some ((n - 1) / 2, (n - 1) % 2 = 1)

theorem litOfSym_litSym (lit : Lit) : litOfSym (litSym lit) = some lit := by
  obtain ⟨v, b⟩ := lit
  cases b with
  | false =>
    have hne : 2 * v + 0 + 1 ≠ 0 := by omega
    have e0 : (if (false : Bool) = true then (1 : Nat) else 0) = 0 := rfl
    simp only [litSym, e0, litOfSym, if_neg hne]
    have e1 : 2 * v + 0 + 1 - 1 = 2 * v := by omega
    rw [e1]
    simp only [Prod.mk.injEq, Option.some.injEq]
    constructor
    · exact Nat.mul_div_cancel_left v (by omega)
    · have h0 : (2 * v) % 2 = 0 := Nat.mul_mod_right 2 v
      rw [h0]
      rfl
  | true =>
    have hne : 2 * v + 1 + 1 ≠ 0 := by omega
    simp only [litSym, if_true, litOfSym, if_neg hne]
    have e1 : 2 * v + 1 + 1 - 1 = 2 * v + 1 := by omega
    rw [e1]
    simp only [Prod.mk.injEq, Option.some.injEq]
    constructor
    · omega
    · have h1 : (2 * v + 1) % 2 = 1 := by omega
      rw [h1]
      rfl

/-- Decodificar una clausula codificada: filterMap con litOfSym. -/
def decodeClause (cl : List Symbol) : List Lit := cl.filterMap litOfSym

theorem decodeClause_map_litSym (cl : List Lit) : decodeClause (cl.map litSym) = cl := by
  induction cl with
  | nil => rfl
  | cons a as ih =>
    simp only [decodeClause, List.map_cons, List.filterMap_cons, litOfSym_litSym]
    show a :: decodeClause (List.map litSym as) = a :: as
    rw [ih]

/-- Partir una lista de simbolos en segmentos separados por 0,
    preservando los segmentos vacios (una clausula vacia es [0]). -/
def splitZeroAux (cur : List Symbol) : List Symbol → List (List Symbol)
  | [] => if cur = [] then [] else [cur.reverse]
  | 0 :: rest => cur.reverse :: splitZeroAux [] rest
  | s :: rest => splitZeroAux (s :: cur) rest

def splitZero (l : List Symbol) : List (List Symbol) := splitZeroAux [] l

def decodeClauses (l : List Symbol) : List (List Lit) :=
  (splitZero l).map decodeClause

theorem splitZeroAux_map_litSym_append {xs : List Lit} {cur : List Symbol}
    {rest : List Symbol} :
    splitZeroAux cur (xs.map litSym ++ [0] ++ rest) =
      (cur.reverse ++ xs.map litSym) :: splitZeroAux [] rest := by
  induction xs generalizing cur with
  | nil => simp only [List.map_nil, List.nil_append, List.append_nil]; rfl
  | cons a as ih =>
    show splitZeroAux (litSym a :: cur) (as.map litSym ++ [0] ++ rest) =
      (cur.reverse ++ (litSym a :: as.map litSym)) :: splitZeroAux [] rest
    rw [ih (cur := litSym a :: cur)]
    congr 1
    simp [List.reverse_cons, List.append_assoc]

theorem decodeClauses_flatMap {φ : List (List Lit)} :
    decodeClauses (φ.flatMap (fun cl => cl.map litSym ++ [0])) = φ := by
  induction φ with
  | nil => rfl
  | cons cl rest ih =>
    rw [List.flatMap_cons]
    show decodeClauses (cl.map litSym ++ [0] ++
      rest.flatMap (fun cl => cl.map litSym ++ [0])) = cl :: rest
    unfold decodeClauses splitZero
    rw [splitZeroAux_map_litSym_append]
    simp only [List.reverse_nil, List.nil_append, List.map_cons]
    rw [decodeClause_map_litSym]
    exact congrArg (cl :: ·) ih

/-- Puente encodeSym <-> encode: la serializacion es fiel. Decodificar
    encodeSym con los separadores 0 y litOfSym recupera exactamente
    encode. Esto (mas litSym_inj) es lo que permite transferir
    Satisfiable entre la formula y su cadena de simbolos. -/
theorem decodeClauses_encodeSym {M : Machine} {input : List Symbol} {T : Nat} :
    decodeClauses (encodeSym M input T) = encode M input T :=
  decodeClauses_flatMap

/-- Transferencia de Satisfiable: satisfacer encode es equivalente
    a satisfacer la decodificacion de su serializacion. -/
theorem satisfiable_encodeSym_iff {M : Machine} {input : List Symbol} {T : Nat} :
    Satisfiable (decodeClauses (encodeSym M input T)) ↔
      Satisfiable (encode M input T) := by
  rw [decodeClauses_encodeSym]

end PvsNP
