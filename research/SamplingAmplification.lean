import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite amplification by independent rounds, used in note 25. -/

namespace SamplingAmplification

variable {Ω X Y : Type*} [Fintype Ω] [DecidableEq Ω]

/-- If a bad event has at most `b` choices for each input, a list of `t` rounds
can simultaneously avoid the bad event in at least one round for every input. -/
theorem exists_avoiding_rounds (D : Finset X) (bad : X → Finset Ω) (b t : ℕ)
    (hb : ∀ x ∈ D, (bad x).card ≤ b)
    (h : D.card * b ^ t < (Fintype.card Ω) ^ t) :
    ∃ a : Fin t → Ω, ∀ x ∈ D, ∃ i, a i ∉ bad x := by
  classical
  let badSeq : X → Finset (Fin t → Ω) := fun x => Fintype.piFinset fun _ => bad x
  have hc (x : X) : (badSeq x).card = (bad x).card ^ t :=
    Fintype.card_piFinset_const (bad x) t
  have hu : (D.biUnion badSeq).card < (Finset.univ : Finset (Fin t → Ω)).card := by
    calc
      _ ≤ ∑ x ∈ D, (badSeq x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ D, b ^ t := Finset.sum_le_sum fun x hx => by
        rw [hc]; exact Nat.pow_le_pow_left (hb x hx) _
      _ = D.card * b ^ t := by simp
      _ < _ := by simpa using h
  obtain ⟨a, ha⟩ := Finset.sdiff_nonempty_of_card_lt_card hu
  refine ⟨a, ?_⟩
  intro x hx
  by_contra hn
  have hall : ∀ i, a i ∈ bad x := by simpa using hn
  have ham : a ∈ D.biUnion badSeq :=
    Finset.mem_biUnion.mpr ⟨x, hx, Fintype.mem_piFinset.mpr hall⟩
  exact (Finset.mem_sdiff.mp ha).2 ham

/-- Each negative input differs from each candidate on at least `card Ω - c`
coordinates. A fixed list of samples then rejects all negative inputs. -/
theorem exists_separating_samples (D : Finset X) (S : Finset Y)
    (agree : X → Y → Finset Ω) (c r t : ℕ)
    (hc : ∀ x ∈ D, ∀ y ∈ S, (agree x y).card ≤ c)
    (h : D.card * (S.card * c ^ r) ^ t < ((Fintype.card Ω) ^ r) ^ t) :
    ∃ a : Fin t → Fin r → Ω, ∀ x ∈ D, ∃ i, ∀ y ∈ S, ∃ j, a i j ∉ agree x y := by
  classical
  let samples : X → Y → Finset (Fin r → Ω) :=
    fun x y => Fintype.piFinset fun _ => agree x y
  let bad : X → Finset (Fin r → Ω) := fun x => S.biUnion (samples x)
  have hb (x : X) (hx : x ∈ D) : (bad x).card ≤ S.card * c ^ r := by
    calc
      _ ≤ ∑ y ∈ S, (samples x y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S, c ^ r := Finset.sum_le_sum fun y hy => by
        rw [show (samples x y).card = (agree x y).card ^ r from
          Fintype.card_piFinset_const _ _]
        exact Nat.pow_le_pow_left (hc x hx y hy) _
      _ = _ := by simp
  have h' : D.card * (S.card * c ^ r) ^ t < (Fintype.card (Fin r → Ω)) ^ t := by
    simpa using h
  obtain ⟨a, ha⟩ := exists_avoiding_rounds D bad _ t hb h'
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := ha x hx
  refine ⟨i, ?_⟩
  intro y hy
  by_contra hn
  have hall : ∀ j, a i j ∈ agree x y := by simpa using hn
  apply hi
  exact Finset.mem_biUnion.mpr ⟨y, hy, Fintype.mem_piFinset.mpr hall⟩

end SamplingAmplification
