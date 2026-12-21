-- Formalizacion de la Exponential Time Hypothesis (ETH) y su relacion
-- con P vs NP. Con Mathlib (analisis). Alcance honesto: el decider M
-- y su tiempo peor caso tau son abstractos; la instanciacion con
-- maquinas de Turing de Mathlib es un paso posterior. Lo que se
-- formaliza aqui es el contenido logico exacto de ETH y de la
-- refutacion anunciada en octubre de 2026 (notes/08, notes/09):
-- ETH dice que ningun decider de 3-SAT corre en tiempo 2^{o(n)}.
-- Subexp tau significa log(tau(n))/(n+1) -> 0, equivalente a
-- tau(n) = 2^{o(n)} (logaritmo natural y base 2 difieren por una
-- constante, irrelevante para o(.) ).

import Mathlib

import Formalization.SolutionSat3Sat

import Formalization.MachineTimeDefs

open Filter Asymptotics Real Topology

namespace PvsNP

def Subexp (τ : Nat → Nat) : Prop :=
  Tendsto (fun n : Nat => Real.log (τ n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)

/-- M decide satisfacibilidad (en el sentido de los enunciados de
    las notas: si es satisfactoria, responde true; si no, false). -/
def Decides (M : List (List Lit) → Bool) : Prop :=
  ∀ φ, (Satisfiable φ → M φ = true) ∧ (¬ Satisfiable φ → M φ = false)

/-- Tiempo polinómico peor caso: existe k con tau(n) <= (n+1)^k. -/
def PolyTime (τ : Nat → Nat) : Prop := ∃ k, ∀ n, τ n ≤ (n + 1) ^ k

/-- La Exponential Time Hypothesis (Impagliazzo-Paturi, 1999):
    ningun decider de 3-SAT tiene tiempo subexponencial. -/
def ETH : Prop := ∀ M τ, Decides M → ¬ Subexp τ

/-- Lo que afirmaron OpenAI (25-oct-2026) y Claude/Anthropic
    (27-oct-2026): existe un decider subexponencial. -/
def ETHFalse : Prop := ∃ M τ, Decides M ∧ Subexp τ

/-- ETH reformulada con el tiempo ligado a la máquina (ver
    `MachineTimeDefs`): `Tbound` no es una función libre, es la cota
    de pasos de trazas aceptantes para el decisor `(M, enc)`, medida
    en la longitud de la codificación `enc φ`. La versión abstracta
    `ETH` anterior es refutable por ese desacoplamiento
    (`SolutionEth.not_ETH_abstract`); esta no lo es por construcción,
    porque `Subexp Tbound` ahora habla del tiempo real de la máquina. -/
def ETH_machine : Prop :=
  ∀ M enc Tbound, DecidesCNF_inTime M enc Tbound → ¬ Subexp Tbound

/-- La refutación de la ETH reformulada: un decisor de CNF con
    tiempo subexponencial medido en pasos. -/
def ETHFalse_machine : Prop :=
  ∃ M enc Tbound, DecidesCNF_inTime M enc Tbound ∧ Subexp Tbound

end PvsNP
