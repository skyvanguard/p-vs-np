-- MachineTimeDefs: P, NP y decisores de CNF vinculados al modelo de
-- máquina de CookLevinDefs. Sin Mathlib.
--
-- Por qué existe este archivo (auditoría de notes/10, paso 2):
--   * `Definitions.InNP` solo exige corrección (completitud + solidez)
--     para un `Verifier` booleano y una cota de certificado `p`;
--     no hay ninguna cota de tiempo de ejecución. Con ese enunciado
--     cualquier `L` es "InNP" (ver `deterministic_implies_InNP`),
--     así que `InNP` por sí solo no distingue P de NP.
--   * En `EthDefs`, el `τ` de `Subexp τ` es una función libre, sin
--     relación con el decisor `M`. `SolutionEth.not_ETH_abstract`
--     formaliza la consecuencia: la ETH abstracta es refutable
--     emparejando cualquier decisor clásico con `τ ≡ 1`.
-- Aquí el tiempo es el número `T` de pasos `Step` de una traza
-- aceptante (`AcceptingTrace M input T`): un paso es una transición
-- `Step`, la entrada es una lista de símbolos sobre la cinta y
-- `Tbound` se evalúa en la longitud de la codificación. Eso es
-- exactamente lo que falta en los modelos abstractos anteriores.

import Formalization.CookLevinDefs

namespace PvsNP

/-- Determinista: a lo sumo una transición por (estado, símbolo).
    La no determinismo del modelo es una lista de transiciones;
    determinismo es acotar esa lista por 1. -/
def Deterministic (M : Machine) : Prop := ∀ q s, (M.trans q s).length ≤ 1

/-- Cota polinómica para una función de tiempo, en la misma forma
    que la usada en `NP_Language` (`∃ k, ∀ n, Tbound n ≤ (n + 1) ^ k`). -/
def PolyTimeBound (Tbound : Nat → Nat) : Prop :=
  ∃ k, ∀ n, Tbound n ≤ (n + 1) ^ k

/-- Un lenguaje (sobre cintas de símbolos) está en P en este modelo si
    una máquina determinista válida lo decide con una traza aceptante
    de a lo sumo `Tbound input.length` pasos. -/
def InP (L : List Symbol → Bool) : Prop :=
  ∃ (M : Machine) (Tbound : Nat → Nat),
    M.Valid ∧ Deterministic M ∧ PolyTimeBound Tbound ∧
      ∀ input, (∀ s ∈ input, s ∈ M.symbols) →
        (L input = true ↔ AcceptingTrace M input (Tbound input.length))

/-- Igual que `InP`, sin determinismo: NP vía máquinas no deterministas
    con tiempo polinómico en la longitud de la entrada. -/
def InNP_machine (L : List Symbol → Bool) : Prop :=
  ∃ (M : Machine) (Tbound : Nat → Nat),
    M.Valid ∧ PolyTimeBound Tbound ∧
      ∀ input, (∀ s ∈ input, s ∈ M.symbols) →
        (L input = true ↔ AcceptingTrace M input (Tbound input.length))

/-- P ⊆ NP en el modelo de máquinas: misma máquina y misma cota de
    pasos; la determinismo solo estrecha la clase de máquinas. -/
theorem InP_imp_InNP_machine {L : List Symbol → Bool} (h : InP L) :
    InNP_machine L := by
  obtain ⟨M, Tbound, hM, _hdet, hk, hacc⟩ := h
  exact ⟨M, Tbound, hM, hk, hacc⟩

/-- Un decisor de CNF con tiempo ligado a la máquina: `enc` codifica
    la fórmula como cinta y la equivalencia con `AcceptingTrace`
    exige aceptar en `Tbound (enc φ).length` pasos, no en un tiempo
    abstracto. La medida de tamaño es la longitud de la codificación;
    fijar otra medida (variables, cláusulas) es una decisión que hay
    que declarar, no un detalle libre. -/
def DecidesCNF_inTime (M : Machine) (enc : List (List Lit) → List Symbol)
    (Tbound : Nat → Nat) : Prop :=
  M.Valid ∧ ∀ φ, (∀ s ∈ enc φ, s ∈ M.symbols) →
    (Satisfiable φ ↔ AcceptingTrace M (enc φ) (Tbound (enc φ).length))

end PvsNP
