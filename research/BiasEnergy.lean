import Mathlib

/-! A finite energy identity for the block sampler of note 32. -/

namespace BiasEnergy

open Finset

variable {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]

def transform (χ : A → X → ℝ) (f : X → ℝ) (a : A) : ℝ :=
  ∑ x, χ a x * f x

/-- Parseval in unnormalized form, given orthogonality of the columns. -/
theorem energy (χ : A → X → ℝ)
    (orth : ∀ x y, (∑ a, χ a x * χ a y) =
      if x = y then (Fintype.card X : ℝ) else 0) (f : X → ℝ) :
    (∑ a, (transform χ f a)^2) = (Fintype.card X : ℝ) * ∑ x, (f x)^2 := by
  classical
  calc
    _ = ∑ a, ∑ x, ∑ y, (χ a x * χ a y) * (f x * f y) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [transform, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ∑ x, ∑ y, (∑ a, χ a x * χ a y) * (f x * f y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_mul]
    _ = _ := by
      simp_rw [orth]
      simp [ite_mul, Finset.mul_sum, pow_two]

/-- A diagonal action on the transform contracts the squared norm. -/
theorem contraction (χ : A → X → ℝ)
    (orth : ∀ x y, (∑ a, χ a x * χ a y) =
      if x = y then (Fintype.card X : ℝ) else 0)
    [Nonempty X] (f g : X → ℝ) (eigenvalue : A → ℝ) (β : ℝ)
    (eigen : ∀ a, transform χ g a = eigenvalue a * transform χ f a)
    (bound : ∀ a, transform χ f a ≠ 0 → (eigenvalue a)^2 ≤ β^2) :
    (∑ x, (g x)^2) ≤ β^2 * ∑ x, (f x)^2 := by
  classical
  have h : (∑ a, (transform χ g a)^2) ≤
      β^2 * ∑ a, (transform χ f a)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    by_cases hf : transform χ f a = 0
    · rw [eigen, hf, mul_zero]
      simp
    · rw [eigen, mul_pow]
      exact mul_le_mul_of_nonneg_right (bound a hf) (sq_nonneg _)
  rw [energy χ orth g, energy χ orth f] at h
  have hp : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ β ^ 2 * ((Fintype.card X : ℝ) * ∑ x, f x ^ 2) := h
    _ = _ := by ring

omit [DecidableEq X] in
/-- If the centered block average contracts energy, few blocks can miss.
Here `bad` contains the starting points whose block average is zero, so
the centered average there equals `-α`. -/
theorem few_misses (bad : Finset X) (f g : X → ℝ) (α β : ℝ)
    (hα : 0 < α)
    (hf : (∑ x, (f x)^2) ≤ (Fintype.card X : ℝ) * α * (1 - α))
    (hg : (∑ x, (g x)^2) ≤ β^2 * ∑ x, (f x)^2)
    (hbad : ∀ x ∈ bad, g x = -α)
    (hsmall : 16 * β^2 * (1 - α) ≤ α) :
    16 * bad.card ≤ Fintype.card X := by
  classical
  have hb : (bad.card : ℝ) * α^2 ≤ ∑ x, (g x)^2 := by
    calc
      _ = ∑ x ∈ bad, (g x)^2 := by
        rw [show (∑ x ∈ bad, (g x)^2) = ∑ _x ∈ bad, α^2 by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hbad x hx, neg_sq]]
        simp
      _ ≤ ∑ x, (g x)^2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) 
          (fun x _ _ => sq_nonneg _)
  have hc : (bad.card : ℝ) * α^2 ≤ β^2 * ((Fintype.card X : ℝ) * α * (1 - α)) :=
    hb.trans (hg.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg _)))
  have hn : (0 : ℝ) ≤ Fintype.card X := by positivity
  have hd := mul_le_mul_of_nonneg_left hsmall hn
  have he : (16 : ℝ) * bad.card ≤ Fintype.card X := by
    nlinarith [sq_pos_of_pos hα]
  exact_mod_cast he

/-- The parameters of note 32 satisfy the numerical condition for misses. -/
theorem small_parameters (v α : ℝ) (hv : 1 ≤ v) (ha : 1 / v ≤ α) :
    16 * (1 / (4 * v))^2 * (1 - α) ≤ α := by
  have hv0 : 0 < v := by linarith
  have hav : 1 ≤ α * v := (div_le_iff₀ hv0).mp ha
  have ha0 : 0 ≤ α := by nlinarith
  have hv2 : v ≤ v^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hv2 ha0
  calc
    _ = (1 - α) / v^2 := by field_simp; ring
    _ ≤ α := (div_le_iff₀ (sq_pos_of_pos hv0)).mpr (by nlinarith)

end BiasEnergy

namespace WalshBlocks

open Finset

def signZ (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

def sign (x : ZMod 2) : ℝ := signZ x

private theorem signZ_add : ∀ x y : ZMod 2, signZ (x + y) = signZ x * signZ y := by decide

private theorem signZ_square : ∀ x : ZMod 2, signZ x ^ 2 = 1 := by decide

theorem sign_add (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
  unfold sign
  exact_mod_cast signZ_add x y

theorem sign_square (x : ZMod 2) : sign x ^ 2 = 1 := by
  unfold sign
  exact_mod_cast signZ_square x

def walsh {n : ℕ} (a x : Fin n → ZMod 2) : ℝ :=
  ∏ i, sign (a i * x i)

theorem walsh_add {n : ℕ} (a x y : Fin n → ZMod 2) :
    walsh a (x + y) = walsh a x * walsh a y := by
  simp only [walsh, Pi.add_apply, mul_add, sign_add, Finset.prod_mul_distrib]

theorem bit_orth (x y : ZMod 2) :
    (∑ a : ZMod 2, sign (a * x) * sign (a * y)) = if x = y then 2 else 0 := by
  have h : ∀ x y : ZMod 2, (∑ a : ZMod 2, signZ (a * x) * signZ (a * y)) =
      if x = y then 2 else 0 := by decide
  unfold sign
  exact_mod_cast h x y

theorem walsh_orth (n : ℕ) (x y : Fin n → ZMod 2) :
    (∑ a, walsh a x * walsh a y) =
      if x = y then (Fintype.card (Fin n → ZMod 2) : ℝ) else 0 := by
  classical
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : ZMod 2) => sign (a * x i) * sign (a * y i))]
  simp_rw [bit_orth]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using h
    have : (∏ i, (if x i = y i then (2 : ℝ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simpa [h] using this

theorem walsh_square {n : ℕ} (a x : Fin n → ZMod 2) : walsh a x ^ 2 = 1 := by
  simp only [walsh, ← Finset.prod_pow, sign_square, Finset.prod_const_one]

theorem shift_sum {n : ℕ} (a z : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ) :
    (∑ x, walsh a x * f (x + z)) = walsh a z * ∑ x, walsh a x * f x := by
  classical
  have hs : (∑ x, walsh a x * f (x + z)) * walsh a z = ∑ x, walsh a x * f x := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ x, walsh a (x + z) * f (x + z) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [walsh_add]
        ring
      _ = _ := (Equiv.sum_comp (Equiv.addRight z) (fun x => walsh a x * f x))
  calc
    _ = ((∑ x, walsh a x * f (x + z)) * walsh a z) * walsh a z := by
      rw [mul_assoc, ← pow_two, walsh_square, mul_one]
    _ = _ := by rw [hs]; ring

noncomputable def average {n : ℕ} {I : Type*} [Fintype I] (d : I → Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  (∑ j, f (x + d j)) / Fintype.card I

noncomputable def coefficient {n : ℕ} {I : Type*} [Fintype I] (d : I → Fin n → ZMod 2)
    (a : Fin n → ZMod 2) : ℝ := (∑ j, walsh a (d j)) / Fintype.card I

theorem diagonal {n : ℕ} {I : Type*} [Fintype I] (d : I → Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ℝ) (a : Fin n → ZMod 2) :
    BiasEnergy.transform walsh (average d f) a =
      coefficient d a * BiasEnergy.transform walsh f a := by
  classical
  simp only [BiasEnergy.transform, average, coefficient]
  simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [shift_sum]
  rw [← Finset.sum_mul]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem average_contraction {n : ℕ} {I : Type*} [Fintype I]
    (d : I → Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ) (β : ℝ)
    (h : ∀ a, BiasEnergy.transform walsh f a ≠ 0 → (coefficient d a)^2 ≤ β^2) :
    (∑ x, (average d f x)^2) ≤ β^2 * ∑ x, (f x)^2 := by
  classical
  exact BiasEnergy.contraction walsh (walsh_orth n) f (average d f)
    (coefficient d) β (diagonal d f) h

theorem mean_zero_contraction {n : ℕ} {I : Type*} [Fintype I]
    (d : I → Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ) (β : ℝ)
    (hf : (∑ x, f x) = 0)
    (hb : ∀ a : Fin n → ZMod 2, a ≠ 0 → (coefficient d a)^2 ≤ β^2) :
    (∑ x, (average d f x)^2) ≤ β^2 * ∑ x, (f x)^2 := by
  apply average_contraction d f β
  intro a ha
  apply hb a
  intro h
  subst a
  apply ha
  simpa [BiasEnergy.transform, walsh, sign, signZ] using hf

/-- A multiset of shifts with small nontrivial Walsh coefficients misses
any dense set on at most a sixteenth of starting points. -/
theorem block_misses {n : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (d : I → Fin n → ZMod 2) (E : Finset (Fin n → ZMod 2)) (α β : ℝ)
    (hα : 0 < α) (hmean : (E.card : ℝ) = Fintype.card (Fin n → ZMod 2) * α)
    (hsmall : 16 * β^2 * (1 - α) ≤ α)
    (hb : ∀ a : Fin n → ZMod 2, a ≠ 0 → (coefficient d a)^2 ≤ β^2) :
    16 * ((Finset.univ : Finset (Fin n → ZMod 2)).filter
      (fun x => ∀ j, x + d j ∉ E)).card ≤ Fintype.card (Fin n → ZMod 2) := by
  classical
  let f : (Fin n → ZMod 2) → ℝ := fun x => (if x ∈ E then 1 else 0) - α
  have hsum : (∑ x : Fin n → ZMod 2, (if x ∈ E then (1 : ℝ) else 0)) = E.card := by
    simp
  have hf : (∑ x, f x) = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hmean]
    ring
  have hs (x : Fin n → ZMod 2) : (f x)^2 =
      (if x ∈ E then (1 : ℝ) else 0) * (1 - 2 * α) + α^2 := by
    by_cases hx : x ∈ E
    · simp [f, hx]
      ring
    · simp [f, hx]
  have hsq : (∑ x, (f x)^2) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) * α * (1 - α) := by
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hmean]
    nlinarith
  apply BiasEnergy.few_misses _ f (average d f) α β hα hsq
    (mean_zero_contraction d f β hf hb) _ hsmall
  intro x hx
  have hx' : ∀ j, x + d j ∉ E := (Finset.mem_filter.mp hx).2
  simp [average, f, hx']
  have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

#print axioms walsh_orth

end WalshBlocks

#print axioms BiasEnergy.contraction
#print axioms BiasEnergy.few_misses
#print axioms BiasEnergy.small_parameters
#print axioms WalshBlocks.block_misses
