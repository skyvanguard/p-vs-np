import Mathlib

/-! Finite selection and shrinkage used in note 32. -/

namespace LocalCounting

variable {C U : Type*} [Fintype U] [Nonempty U]

/-- If each candidate survives on at most a sixteenth of the blocks,
some block leaves at most a sixteenth of the candidates. -/
theorem exists_small_block (V : Finset C) (survives : C → U → Prop)
    [DecidableRel survives]
    (h : ∀ c ∈ V, 16 * ((Finset.univ : Finset U).filter (survives c)).card ≤
      Fintype.card U) :
    ∃ u : U, 16 * (V.filter fun c => survives c u).card ≤ V.card := by
  classical
  have hs : (∑ u : U, 16 * (V.filter fun c => survives c u).card) ≤
      ∑ _u : U, V.card := by
    calc
      _ = ∑ c ∈ V, 16 * ((Finset.univ : Finset U).filter (survives c)).card := by
        simp_rw [Finset.card_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _c ∈ V, Fintype.card U := Finset.sum_le_sum h
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨u, _, hu⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  exact ⟨u, hu⟩

omit [Fintype U] [Nonempty U] in
/-- A minimum factor-two estimate gives a factor-four loss. -/
theorem estimated_block (w estimate : U → ℕ) (z : U)
    (hlo : ∀ u, w u ≤ 2 * estimate u)
    (hhi : ∀ u, estimate u ≤ 2 * w u)
    (hmin : ∀ u, estimate z ≤ estimate u)
    (v : ℕ) (h : ∃ u, 16 * w u ≤ v) : 4 * w z ≤ v := by
  classical
  obtain ⟨u, hu⟩ := h
  have := hlo z
  have := hhi u
  have := hmin u
  omega

/-- Combining the block average and the estimated minimum gives the
shrinkage used in each round. -/
theorem exists_shrinking_block (V : Finset C) (survives : C → U → Prop)
    [DecidableRel survives]
    (h : ∀ c ∈ V, 16 * ((Finset.univ : Finset U).filter (survives c)).card ≤
      Fintype.card U)
    (estimate : U → ℕ)
    (hlo : ∀ u, (V.filter fun c => survives c u).card ≤ 2 * estimate u)
    (hhi : ∀ u, estimate u ≤ 2 * (V.filter fun c => survives c u).card) :
    ∃ z : U, (∀ u, estimate z ≤ estimate u) ∧
      4 * (V.filter fun c => survives c z).card ≤ V.card := by
  classical
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image (Finset.univ : Finset U) estimate
    Finset.univ_nonempty
  have hm : ∀ u, estimate z ≤ estimate u := fun u => hz u (Finset.mem_univ u)
  exact ⟨z, hm, estimated_block _ estimate z hlo hhi hm _
    (exists_small_block V survives h)⟩

/-- After `q+1` rounds of at least factor-two shrinkage, no candidates remain. -/
theorem exhausted (v : ℕ → ℕ) (q : ℕ) (h₀ : v 0 ≤ 2 ^ q)
    (h : ∀ i ≤ q, 2 * v (i + 1) ≤ v i) : v (q + 1) = 0 := by
  have bound : ∀ i, i ≤ q + 1 → 2 ^ i * v i ≤ 2 ^ q := by
    intro i
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      intro hi
      have hi' : i ≤ q := by omega
      calc
        2 ^ (i + 1) * v (i + 1) = 2 ^ i * (2 * v (i + 1)) := by
          rw [pow_succ]; ac_rfl
        _ ≤ 2 ^ i * v i := Nat.mul_le_mul_left _ (h i hi')
        _ ≤ 2 ^ q := ih (by omega)
  by_contra hn
  have hp : 0 < v (q + 1) := Nat.pos_of_ne_zero hn
  have hh : 2 ^ (q + 1) ≤ 2 ^ q := calc
    _ = 2 ^ (q + 1) * 1 := by simp
    _ ≤ 2 ^ (q + 1) * v (q + 1) := Nat.mul_le_mul_left _ hp
    _ ≤ _ := bound _ (by omega)
  have ht : 2 ^ q < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end LocalCounting

#print axioms LocalCounting.exists_shrinking_block
#print axioms LocalCounting.exhausted
