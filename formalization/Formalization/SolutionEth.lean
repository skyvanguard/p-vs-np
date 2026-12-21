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

import Formalization.EthDefs
import Mathlib

import Formalization.SolutionSat3Sat

open Filter Asymptotics Real Topology

namespace PvsNP

theorem eth_iff_not_ethFalse : ETH ↔ ¬ ETHFalse := by
  constructor
  · intro h ⟨M, τ, hdec, hsub⟩
    exact h M τ hdec hsub
  · intro h M τ hdec hsub
    exact h ⟨M, τ, hdec, hsub⟩

/-- El logaritmo de (n+1)^k dividido por (n+1) tiende a 0. -/
theorem tendsto_log_pow_div {k : Nat} :
    Tendsto (fun n : Nat => Real.log (((n : ℝ) + 1) ^ k) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun n : Nat => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    hlog.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have : (fun n : Nat => Real.log (((n : ℝ) + 1) ^ k) / ((n : ℝ) + 1)) =
      fun n : Nat => (k : ℝ) * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
    funext n; rw [Real.log_pow]; ring
  rw [this]
  simpa using tendsto_const_nhds.mul hcomp

theorem polyTime_imp_subexp {τ : Nat → Nat} (h : PolyTime τ) : Subexp τ := by
  obtain ⟨k, hk⟩ := h
  have hbound : ∀ n, (0:ℝ) ≤ Real.log (τ n : ℝ) ∧
      Real.log (τ n : ℝ) ≤ Real.log (((n : ℝ) + 1) ^ k) := by
    intro n
    constructor
    · rcases Nat.eq_zero_or_pos (τ n) with h0 | hpos
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ (τ n : ℝ) := by exact_mod_cast hpos
        exact Real.log_nonneg this
    · rcases Nat.eq_zero_or_pos (τ n) with h0 | hpos
      · rw [h0]; simp
        exact mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n; linarith))
      · apply Real.log_le_log (by exact_mod_cast hpos)
        have hcast : ((τ n : ℝ)) ≤ (((n : ℝ) + 1) ^ k) := by
          have hle : τ n ≤ (n + 1) ^ k := hk n
          exact_mod_cast hle
        exact hcast
  have hupper : ∀ n, Real.log (τ n : ℝ) / ((n : ℝ) + 1) ≤
      Real.log (((n : ℝ) + 1) ^ k) / ((n : ℝ) + 1) := by
    intro n
    exact div_le_div_of_nonneg_right (hbound n).2 (by positivity)
  have hlower : ∀ n, (0:ℝ) ≤ Real.log (τ n : ℝ) / ((n : ℝ) + 1) := by
    intro n
    exact div_nonneg (hbound n).1 (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_pow_div (k := k)) (Filter.Eventually.of_forall hlower)
    (Filter.Eventually.of_forall hupper)

/-- ETH implica que 3-SAT no se decide en tiempo polinómico
    (en el modelo abstracto de Decides/PolyTime). -/
theorem eth_imp_no_polyTime (h : ETH) :
    ¬ ∃ M τ, Decides M ∧ PolyTime τ := by
  rintro ⟨M, τ, hdec, hpoly⟩
  exact h M τ hdec (polyTime_imp_subexp hpoly)

#print axioms eth_imp_no_polyTime
#print axioms polyTime_imp_subexp

end PvsNP
