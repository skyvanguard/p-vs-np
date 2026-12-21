-- CookLevinCounters: contadores unarios para la codificacion de
-- indices (stateVar / headVar / symVar). La interfaz ComputesInSteps
-- (desde cabezal arbitrario) no encaja con incrementReturnMachine,
-- cuyas trazas parten de cabezal 0 y retornan a 0; aqui se fija la
-- variante ComputesInSteps0 (cabezal inicial y final en 0) y se
-- prueba su composicion, que es lo que permite iterar incrementos.
-- Subobjetivo 2 del capstone (CookLevinCapstone). Sin Mathlib salvo
-- ring.

import Mathlib.Tactic.Ring

import Formalization.CookLevinAlgebra
import Formalization.MachineTimeDefs

namespace PvsNP

/-- Variante de ComputesInSteps para maquinas que parten y terminan
    con el cabezal en 0: es la forma que encaja con los contadores
    unarios (incrementReturnMachine), y su composicion es directa
    porque el traspaso de composeMachine no mueve el cabezal. -/
def ComputesInSteps0 (P : List Symbol → Prop) (M : Machine)
    (f : List Symbol → List Symbol) (h : Nat → Nat)
    (lb : Nat → Nat) (t : Nat → Nat) : Prop :=
  ∀ (input : List Symbol), P input →
    ∃ T, T ≤ t input.length ∧ ∃ trace : Nat → Config,
      (trace 0).1 = M.start ∧ (trace 0).2.1 = 0 ∧ (trace 0).2.2 = input ∧
      (∀ u, u < T → Step M (trace u) (trace (u + 1))) ∧
      (∀ u, u < T → (trace u).1 ≠ M.accept) ∧
      (∀ u, u ≤ T → (trace u).1 < M.states.length) ∧
      (trace T).1 = M.accept ∧ (trace T).2.1 = h input.length ∧
      (trace T).2.2 = f input ∧ (f input).length = lb input.length

namespace ComputesInSteps0

/-- composeMachine preserva ComputesInSteps0 cuando la primera
    maquina retorna el cabezal a 0 (h1 ≡ 0): la segunda arranca
    exactamente en el cabezal final de la primera, y la transformacion
    de cinta se compone. Se exige que la primera deje la cinta no
    vacia (hh1lt), para que el traspaso reescriba el simbolo leido
    sin anexar un blanco. -/
theorem compose {P1 P2 : List Symbol → Prop}
    {M1 M2 : Machine} {f1 h1 lb1 t1} {f2 h2 lb2 t2}
    (hh1 : ∀ len, h1 len = 0)
    (hdom : ∀ (input : List Symbol), P1 input → P2 (f1 input))
    (hh1lt : ∀ (input : List Symbol), P1 input → 0 < (f1 input).length)
    (h1valid : M1.Valid) (h2valid : M2.Valid)
    (spec1 : ComputesInSteps0 P1 M1 f1 h1 lb1 t1)
    (spec2 : ComputesInSteps0 P2 M2 f2 h2 lb2 t2) :
    ComputesInSteps0 P1 (composeMachine M1 M2)
      (fun input => f2 (f1 input))
      (fun len => h2 (lb1 len))
      (fun len => lb2 (lb1 len))
      (fun len => t1 len + 1 + t2 (lb1 len)) := by
  intro input hPin
  obtain ⟨T1, hT1, trace1, hs1, hh1c, htape1, hsteps1, hno1, hstate1,
    hacc1, hhead1, hfinal1, hlen1⟩ := spec1 input hPin
  obtain ⟨T2, hT2, trace2, hs2, hh2c, htape2, hsteps2, hno2, hstate2,
    hacc2, hhead2, hfinal2, hlen2⟩ :=
    spec2 (f1 input) (hdom input hPin)
  have hhead2' : (trace2 0).2.1 = (trace1 T1).2.1 := by
    rw [hh2c, hhead1, hh1]
  have htape2' : (trace2 0).2.2 =
      updateTape (trace1 T1).2.2 (trace1 T1).2.1 (tapeAt (trace1 T1).2.2 (trace1 T1).2.1) := by
    rw [htape2, hfinal1, hhead1, hh1]
    exact (updateTape_tapeAt (hh1lt input hPin)).symm
  have hc := composeMachine_trace_components h1valid h2valid hs1 hh1c htape1
    hsteps1 hno1 hstate1 hacc1 hs2 hhead2' htape2' hsteps2 hno2 hstate2 hacc2
  rw [hlen1] at hT2
  refine ⟨T1 + 1 + T2,
    (by show T1 + 1 + T2 ≤ t1 input.length + 1 + t2 (lb1 input.length); omega),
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
      show (trace1 T1).2.1 = h2 (lb1 input.length)
      rw [hhead1, hh1, ← hlen1, ← hhead2, hh2c]
    | succ T2 =>
      rw [composeTrace_eq_of_gt (by omega : T1 + 1 < T1 + 1 + (T2 + 1))]
      rw [show T1 + 1 + (T2 + 1) - T1 - 1 = T2 + 1 from by omega]
      show (trace2 (T2 + 1)).2.1 = h2 (lb1 input.length)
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

end ComputesInSteps0

/-- incrementReturnMachine cumple ComputesInSteps0 sobre contadores
    unarios: en 2 * k + 2 pasos convierte replicate k 1 en
    replicate (k + 1) 1 y retorna el cabezal a 0. -/
theorem incrementReturnMachine_computesInSteps0 :
    ComputesInSteps0 (fun input => ∃ k, input = List.replicate k 1)
      (incrementReturnMachine 3)
      (fun input => List.replicate (input.length + 1) 1)
      (fun _ => 0)
      (fun len => len + 1)
      (fun len => 2 * len + 2) := by
  intro input hPin
  obtain ⟨k, hk⟩ := hPin
  subst hk
  refine ⟨2 * k + 2, by rw [List.length_replicate], incrementReturnTrace k, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · have hte : t = 2 * k + 1 := by omega
        rw [hte]
        exact incrementReturn_step_accept k
  · intro u hu
    rcases (by omega : u < k ∨ u = k ∨ k < u) with hlt | hue | hgt
    · rw [incrementReturnTrace_eq_of_le (Nat.le_of_lt hlt)]
      show (0 : Nat) ≠ 2
      omega
    · rw [hue, incrementReturnTrace_eq_of_le (Nat.le_refl k)]
      show (0 : Nat) ≠ 2
      omega
    · rw [incrementReturnTrace_eq_of_mid hgt (by omega : u ≤ 2 * k + 1)]
      show (1 : Nat) ≠ 2
      omega
  · intro u hu
    rcases (by omega : u ≤ k ∨ (k < u ∧ u ≤ 2 * k + 1) ∨ u = 2 * k + 2) with hle | ⟨hgt, hle2⟩ | rfl
    · rw [incrementReturnTrace_eq_of_le hle]
      show (0 : Nat) < (incrementReturnMachine 3).states.length
      simp [incrementReturnMachine]
    · rw [incrementReturnTrace_eq_of_mid hgt hle2]
      show (1 : Nat) < (incrementReturnMachine 3).states.length
      simp [incrementReturnMachine]
    · rw [incrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
      show (2 : Nat) < (incrementReturnMachine 3).states.length
      simp [incrementReturnMachine]
  · rw [incrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]; rfl
  · rw [incrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
  · rw [incrementReturnTrace_eq_of_gt (by omega : 2 * k + 1 < 2 * k + 2)]
    show List.replicate (k + 1) 1 = List.replicate ((List.replicate k 1).length + 1) 1
    rw [List.length_replicate]
  · rw [List.length_replicate]


/-- Incrementar un contador unario c veces: componer
    incrementReturnMachine c veces sobre la identidad (que acepta
    de inmediato). Todos los simbolos son 0, 1 o 2, de ahi el
    alfabeto L = 3. -/
def incrementManyMachine : Nat → Machine
  | 0 => identityMachine 3
  | c + 1 => composeMachine (incrementManyMachine c) (incrementReturnMachine 3)

theorem incrementManyMachine_symbols (c : Nat) :
    (incrementManyMachine c).symbols = List.range 3 := by
  induction c with
  | zero => rfl
  | succ c ih => exact ih

theorem incrementManyMachine_valid (c : Nat) :
    (incrementManyMachine c).Valid := by
  induction c with
  | zero => exact identityMachine_valid (by omega)
  | succ c ih =>
    exact composeMachine_valid ih (incrementReturnMachine_valid (by omega))
      (incrementManyMachine_symbols c)

/-- incrementManyMachine c cumple ComputesInSteps0 sobre contadores
    unarios no vacios: en 2 * c * len + c * c + 2 * c pasos convierte
    replicate k 1 en replicate (k + c) 1 y retorna el cabezal a 0.
    El dominio excluye el contador vacio: el traspaso de la primera
    composicion requiere la cinta no vacia (hh1lt). -/
theorem incrementManyMachine_computesInSteps0 (c : Nat) :
    ComputesInSteps0 (fun input => ∃ k, input = List.replicate k 1 ∧ 1 ≤ k)
      (incrementManyMachine c)
      (fun input => List.replicate (input.length + c) 1)
      (fun _ => 0)
      (fun len => len + c)
      (fun len => 2 * c * len + c * c + 2 * c) := by
  induction c with
  | zero =>
    intro input hPin
    obtain ⟨k, rfl, _hk⟩ := hPin
    refine ⟨0, by simp, fun _ => (0, 0, List.replicate k 1), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · intro u hu; omega
    · intro u hu; omega
    · intro u hu
      show (0 : Nat) < (identityMachine 3).states.length
      simp [identityMachine]
    · rfl
    · rfl
    · simp [List.length_replicate]
    · rw [List.length_replicate]
  | succ c ih =>
    have hdom : ∀ (input : List Symbol),
        (∃ k, input = List.replicate k 1 ∧ 1 ≤ k) →
        (∃ k, List.replicate (input.length + c) 1 = List.replicate k 1) := by
      intro input hPin
      obtain ⟨k, rfl, _hk⟩ := hPin
      rw [List.length_replicate]
      exact ⟨k + c, rfl⟩
    have hh1lt : ∀ (input : List Symbol),
        (∃ k, input = List.replicate k 1 ∧ 1 ≤ k) →
        0 < (List.replicate (input.length + c) 1).length := by
      intro input hPin
      obtain ⟨k, rfl, hk⟩ := hPin
      rw [List.length_replicate, List.length_replicate]
      omega
    have hc := ComputesInSteps0.compose
      (M1 := incrementManyMachine c) (M2 := incrementReturnMachine 3)
      (P1 := fun input => ∃ k, input = List.replicate k 1 ∧ 1 ≤ k)
      (P2 := fun input => ∃ k, input = List.replicate k 1)
      (fun _ => rfl) hdom hh1lt
      (incrementManyMachine_valid c) (incrementReturnMachine_valid (by omega))
      ih incrementReturnMachine_computesInSteps0
    convert hc using 2
    · rfl
    · rw [List.length_replicate]
      congr 1
    · omega
    · ring


/-- La cota de pasos de incrementManyMachine c es polinomica en la
    longitud del contador (exponente 1, constante explicita en c). -/
theorem incrementManyMachine_time_poly (c : Nat) :
    PolyTimeBoundC (fun len => 2 * c * len + c * c + 2 * c) := by
  refine ⟨c * c + 4 * c, 1, fun len => ?_⟩
  calc 2 * c * len + c * c + 2 * c
      ≤ (c * c + 4 * c) * len + (c * c + 4 * c) := by
        have h1 : 2 * c * len ≤ (c * c + 4 * c) * len :=
          Nat.mul_le_mul_right len (show 2 * c ≤ c * c + 4 * c from by omega)
        have h2 : c * c + 2 * c ≤ c * c + 4 * c := by omega
        omega
    _ = (c * c + 4 * c) * (len + 1) ^ 1 := by rw [Nat.pow_one]; ring

/-- La longitud de salida de incrementManyMachine c es len + c,
    tambien polinomica (PolyTimeBoundC). -/
theorem incrementManyMachine_lb_poly (c : Nat) :
    PolyTimeBoundC (fun len => len + c) := by
  refine ⟨c + 1, 1, fun len => ?_⟩
  show len + c ≤ (c + 1) * (len + 1) ^ 1
  rw [Nat.pow_one, Nat.mul_add, Nat.mul_one]
  have hle : len ≤ (c + 1) * len := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right (m := c + 1) len (by omega)
  omega

end PvsNP
