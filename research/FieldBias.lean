import Mathlib

/-! Character cancellation and the polynomial-root bound for note 32. -/

namespace FieldBias

open Finset Polynomial

def bitSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem bitSign_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  have h : ∀ x y : ZMod 2, bitSign (x + y) = bitSign x * bitSign y := by decide
  exact h x y

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem sum_sign_zero (L : K →+ ZMod 2) (t : K) (ht : L t = 1) :
    (∑ a, bitSign (L a)) = 0 := by
  classical
  have h : (∑ a, bitSign (L a)) = ∑ a, bitSign (L (a + t)) :=
    (Equiv.sum_comp (Equiv.addRight t) (fun a => bitSign (L a))).symm
  have hs : bitSign (L t) = -1 := by simp [ht, bitSign]
  simp only [map_add, bitSign_add, hs, mul_neg, mul_one, Finset.sum_neg_distrib] at h
  linarith

theorem sum_scaled (L : K →+ ZMod 2) (t : K) (ht : L t = 1) (b : K) :
    (∑ a, bitSign (L (a * b))) = if b = 0 then (Fintype.card K : ℤ) else 0 := by
  classical
  by_cases hb : b = 0
  · simp [hb, bitSign]
  · have h : (∑ a, bitSign (L (a * b))) = ∑ a, bitSign (L a) :=
      Equiv.sum_comp (Equiv.mulRight₀ b hb) (fun a => bitSign (L a))
    rw [h, sum_sign_zero L t ht, if_neg hb]

theorem polynomial_sum (L : K →+ ZMod 2) (t : K) (ht : L t = 1)
    (p : K[X]) :
    (∑ b, ∑ a, bitSign (L (a * p.eval b))) =
      (((Finset.univ : Finset K).filter (fun b => p.eval b = 0)).card : ℤ) * Fintype.card K := by
  classical
  simp_rw [sum_scaled L t ht]
  rw [← Finset.sum_filter]
  simp

theorem polynomial_sum_bound (L : K →+ ZMod 2) (t : K) (ht : L t = 1)
    (p : K[X]) (hp : p ≠ 0) :
    (∑ b, ∑ a, bitSign (L (a * p.eval b))) ≤ (p.natDegree : ℤ) * Fintype.card K := by
  classical
  rw [polynomial_sum L t ht]
  have h : ((Finset.univ : Finset K).filter (fun b => p.eval b = 0)).card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b hb
    have he : p.eval b = 0 := (Finset.mem_filter.mp hb).2
    exact (Polynomial.mem_roots hp).2 he
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

noncomputable def characterPolynomial {n : ℕ} (a : Fin n → ZMod 2) : K[X] :=
  Polynomial.ofFn n (fun i => if a i = 0 then 0 else 1)

omit [Fintype K] in
theorem characterPolynomial_ne_zero {n : ℕ} (a : Fin n → ZMod 2) (ha : a ≠ 0) :
    characterPolynomial (K := K) a ≠ 0 := by
  classical
  intro h
  have hv : (fun i => if a i = 0 then (0 : K) else 1) = 0 :=
    Polynomial.injective_ofFn n (by simpa [characterPolynomial] using h)
  apply ha
  funext i
  have hi := congrFun hv i
  by_contra hn
  apply hn
  simpa using hi

omit [Fintype K] in
theorem characterPolynomial_degree {n : ℕ} (hn : 0 < n) (a : Fin n → ZMod 2) :
    (characterPolynomial (K := K) a).natDegree < n := by
  classical
  exact Polynomial.ofFn_natDegree_lt hn _

noncomputable def shift {n : ℕ} (L : K →+ ZMod 2) (c b : K) : Fin n → ZMod 2 :=
  fun i => L (c * b ^ (i : ℕ))

omit [Fintype K] in
theorem character_eval {n : ℕ} (L : K →+ ZMod 2) (a : Fin n → ZMod 2) (c b : K) :
    (∑ i, a i * shift L c b i) = L (c * (characterPolynomial (K := K) a).eval b) := by
  classical
  have hbit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  simp only [characterPolynomial, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : a i = 0
  · simp [h, shift]
  · simp [hbit _ h, shift]

theorem character_sum_bound {n : ℕ} (L : K →+ ZMod 2) (t : K) (ht : L t = 1)
    (a : Fin n → ZMod 2) (ha : a ≠ 0) :
    (∑ b, ∑ c, bitSign (L (c * (characterPolynomial (K := K) a).eval b))) ≤
      (n : ℤ) * Fintype.card K := by
  classical
  have hn : 0 < n := by
    by_contra h
    have hn' : n = 0 := by omega
    subst n
    exact ha (Subsingleton.elim _ _)
  have hd := characterPolynomial_degree (K := K) hn a
  exact (polynomial_sum_bound L t ht _ (characterPolynomial_ne_zero a ha)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt hd)) (by positivity))

theorem shift_character_sum {n : ℕ} (L : K →+ ZMod 2) (t : K) (ht : L t = 1)
    (a : Fin n → ZMod 2) (ha : a ≠ 0) :
    0 ≤ (∑ b, ∑ c, bitSign (∑ i, a i * shift L c b i)) ∧
    (∑ b, ∑ c, bitSign (∑ i, a i * shift L c b i)) ≤ (n : ℤ) * Fintype.card K := by
  classical
  simp_rw [character_eval]
  constructor
  · rw [polynomial_sum L t ht]
    positivity
  · exact character_sum_bound L t ht a ha

theorem bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert i s hi ih => simp [hi, bitSign_add, ih]

theorem walsh_product {n : ℕ} (a z : Fin n → ZMod 2) :
    (bitSign (∑ i, a i * z i) : ℝ) = ∏ i, (bitSign (a i * z i) : ℝ) := by
  have h := bitSign_sum (Finset.univ : Finset (Fin n)) (fun i => a i * z i)
  exact_mod_cast h

/-- The normalized Walsh coefficient of the indexed field shifts. -/
theorem shift_bias {n : ℕ} (L : K →+ ZMod 2) (t : K) (ht : L t = 1)
    (a : Fin n → ZMod 2) (ha : a ≠ 0) :
    |(∑ b, ∑ c, (bitSign (∑ i, a i * shift L c b i) : ℝ)) /
      (Fintype.card K : ℝ)^2| ≤ (n : ℝ) / Fintype.card K := by
  classical
  obtain ⟨hl, hu⟩ := shift_character_sum L t ht a ha
  have hl' : 0 ≤ (∑ b, ∑ c, (bitSign (∑ i, a i * shift L c b i) : ℝ)) := by
    exact_mod_cast hl
  have hu' : (∑ b, ∑ c, (bitSign (∑ i, a i * shift L c b i) : ℝ)) ≤
      (n : ℝ) * Fintype.card K := by exact_mod_cast hu
  have hk : (0 : ℝ) < Fintype.card K := by positivity
  rw [abs_of_nonneg (div_nonneg hl' (sq_nonneg _))]
  apply (div_le_div_iff₀ (sq_pos_of_pos hk) hk).2
  nlinarith [mul_le_mul_of_nonneg_right hu' (le_of_lt hk)]

/-- A finite field of each positive binary degree has a nonzero bit functional. -/
theorem exists_field_functional (m : ℕ) (hm : m ≠ 0) :
    ∃ (L : GaloisField 2 m →+ ZMod 2) (t : GaloisField 2 m), L t = 1 := by
  classical
  let b := Module.finBasis (ZMod 2) (GaloisField 2 m)
  let i : Fin (Module.finrank (ZMod 2) (GaloisField 2 m)) :=
    ⟨0, by rw [GaloisField.finrank 2 hm]; omega⟩
  refine ⟨(b.coord i).toAddMonoidHom, b i, ?_⟩
  simp [Module.Basis.coord_apply]

theorem exists_sized_field (x : ℕ) (hx : 1 < x) :
    ∃ m : ℕ, m ≠ 0 ∧ x ≤ Nat.card (GaloisField 2 m) ∧
      Nat.card (GaloisField 2 m) < 2 * x ∧
      ∃ (L : GaloisField 2 m →+ ZMod 2) (t : GaloisField 2 m), L t = 1 := by
  let m := Nat.clog 2 x
  have hm : m ≠ 0 := (Nat.clog_pos (by decide) hx).ne'
  have hc : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m hm
  refine ⟨m, hm, ?_, ?_, exists_field_functional m hm⟩
  · rw [hc]
    exact Nat.le_pow_clog (by decide) x
  · rw [hc]
    have hp : 2 ^ m.pred < x := Nat.pow_pred_clog_lt_self (by decide) hx
    rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hm), pow_succ]
    omega

#print axioms polynomial_sum_bound
#print axioms character_sum_bound
#print axioms shift_character_sum
#print axioms shift_bias
#print axioms exists_field_functional
#print axioms exists_sized_field

end FieldBias
