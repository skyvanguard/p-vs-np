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


/-- Version con factor constante de PolyTimeBound. Es la forma
    cerrada bajo suma: con la definicion estricta (n + 1) ^ k, la
    suma de dos cotas puede valer 2 en n = 0, donde (0 + 1) ^ k = 1
    para todo k, asi que PolyTimeBound_add es falsa sin constante. -/
def PolyTimeBoundC (Tbound : Nat → Nat) : Prop :=
  ∃ C k, ∀ n, Tbound n ≤ C * (n + 1) ^ k

/-- Version de dos argumentos, uniforme en el primer argumento y
    polinomica en el segundo: es la forma que produce
    ComputesInSteps.compose (t h0 len) y a la que aplican los
    lemas de composicion de abajo. -/
def PolyTimeBound2 (t : Nat → Nat → Nat) : Prop :=
  ∃ C k, ∀ h0 len, t h0 len ≤ C * (len + 1) ^ k

theorem PolyTimeBound_imp_PolyTimeBoundC {f : Nat → Nat}
    (h : PolyTimeBound f) : PolyTimeBoundC f := by
  obtain ⟨k, hk⟩ := h
  exact ⟨1, k, fun n => by rw [Nat.one_mul]; exact hk n⟩

theorem PolyTimeBoundC_mono {f g : Nat → Nat} (hle : ∀ n, f n ≤ g n)
    (hg : PolyTimeBoundC g) : PolyTimeBoundC f := by
  obtain ⟨C, k, hk⟩ := hg
  exact ⟨C, k, fun n => Nat.le_trans (hle n) (hk n)⟩

theorem PolyTimeBoundC_const_mul {f : Nat → Nat} {c : Nat}
    (hf : PolyTimeBoundC f) : PolyTimeBoundC (fun n => c * f n) := by
  obtain ⟨C, k, hk⟩ := hf
  refine ⟨c * C, k, fun n => ?_⟩
  calc c * f n ≤ c * (C * (n + 1) ^ k) := Nat.mul_le_mul_left c (hk n)
    _ = (c * C) * (n + 1) ^ k := by ac_rfl

/-- Si a <= C * (n + 1) ^ k + 1, entonces a ^ k1 queda acotado por
    (C + 1) ^ k1 * (n + 1) ^ (k * k1). Es el paso clave de la
    composicion: una cota mas uno se absorbe subiendo el exponente. -/
theorem pow_le_pow_of_le_add_one {a C n k k1 : Nat}
    (h : a ≤ C * (n + 1) ^ k + 1) :
    a ^ k1 ≤ (C + 1) ^ k1 * (n + 1) ^ (k * k1) := by
  have h1 : (1 : Nat) ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
  have hle : a ≤ (C + 1) * (n + 1) ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc a ^ k1 ≤ ((C + 1) * (n + 1) ^ k) ^ k1 := Nat.pow_le_pow_left hle k1
    _ = (C + 1) ^ k1 * ((n + 1) ^ k) ^ k1 := Nat.mul_pow _ _ _
    _ = (C + 1) ^ k1 * (n + 1) ^ (k * k1) := by rw [Nat.pow_mul]

theorem PolyTimeBoundC_add {f g : Nat → Nat}
    (hf : PolyTimeBoundC f) (hg : PolyTimeBoundC g) :
    PolyTimeBoundC (fun n => f n + g n) := by
  obtain ⟨C1, k1, hf⟩ := hf
  obtain ⟨C2, k2, hg⟩ := hg
  refine ⟨C1 + C2, max k1 k2, fun n => ?_⟩
  have hp1 : (n + 1) ^ k1 ≤ (n + 1) ^ (max k1 k2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hp2 : (n + 1) ^ k2 ≤ (n + 1) ^ (max k1 k2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (hf n) (Nat.mul_le_mul (Nat.le_refl C1) hp1))
    (Nat.le_trans (hg n) (Nat.mul_le_mul (Nat.le_refl C2) hp2))

theorem PolyTimeBoundC_mul {f g : Nat → Nat}
    (hf : PolyTimeBoundC f) (hg : PolyTimeBoundC g) :
    PolyTimeBoundC (fun n => f n * g n) := by
  obtain ⟨C1, k1, hf⟩ := hf
  obtain ⟨C2, k2, hg⟩ := hg
  refine ⟨C1 * C2, k1 + k2, fun n => ?_⟩
  rw [Nat.pow_add]
  have := Nat.mul_le_mul (hf n) (hg n)
  rwa [show (C1 * (n + 1) ^ k1) * (C2 * (n + 1) ^ k2) =
    (C1 * C2) * ((n + 1) ^ k1 * (n + 1) ^ k2) from by ac_rfl] at this

theorem PolyTimeBoundC_comp {f g : Nat → Nat}
    (hg : PolyTimeBoundC g) (hf : PolyTimeBoundC f) :
    PolyTimeBoundC (fun n => f (g n)) := by
  obtain ⟨Cg, kg, hg⟩ := hg
  obtain ⟨Cf, kf, hf⟩ := hf
  refine ⟨Cf * (Cg + 1) ^ kf, kg * kf, fun n => ?_⟩
  have hpow : (g n + 1) ^ kf ≤ (Cg + 1) ^ kf * (n + 1) ^ (kg * kf) :=
    pow_le_pow_of_le_add_one (a := g n + 1) (C := Cg) (n := n) (k := kg) (k1 := kf) (by
      have := hg n
      omega)
  calc f (g n) ≤ Cf * (g n + 1) ^ kf := hf (g n)
    _ ≤ Cf * ((Cg + 1) ^ kf * (n + 1) ^ (kg * kf)) :=
        Nat.mul_le_mul (Nat.le_refl Cf) hpow
    _ = (Cf * (Cg + 1) ^ kf) * (n + 1) ^ (kg * kf) := by ac_rfl

theorem PolyTimeBound2_add {f g : Nat → Nat → Nat}
    (hf : PolyTimeBound2 f) (hg : PolyTimeBound2 g) :
    PolyTimeBound2 (fun h0 len => f h0 len + g h0 len) := by
  obtain ⟨C1, k1, hf⟩ := hf
  obtain ⟨C2, k2, hg⟩ := hg
  refine ⟨C1 + C2, max k1 k2, fun h0 len => ?_⟩
  have hp1 : (len + 1) ^ k1 ≤ (len + 1) ^ (max k1 k2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hp2 : (len + 1) ^ k2 ≤ (len + 1) ^ (max k1 k2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (hf h0 len) (Nat.mul_le_mul (Nat.le_refl C1) hp1))
    (Nat.le_trans (hg h0 len) (Nat.mul_le_mul (Nat.le_refl C2) hp2))

end PvsNP
