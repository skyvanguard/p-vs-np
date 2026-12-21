import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-! A finite counting lemma for the approximate MCSP promise in note 26.
Tables are represented by their sets of one-positions. -/

namespace EssentialInputs

variable {α : Type*} [DecidableEq α]

def delta (x y : Finset α) : Finset α := (x \ y) ∪ (y \ x)

@[simp] theorem mem_delta {i : α} {x y : Finset α} :
    i ∈ delta x y ↔ (i ∈ x ∧ i ∉ y) ∨ (i ∈ y ∧ i ∉ x) := by
  simp [delta]

def ball (I : Finset α) (d : ℕ) (y : Finset α) : Finset (Finset α) :=
  I.powerset.filter fun x => (delta x y).card < d

theorem card_ball_le (I : Finset α) (d : ℕ) (y : Finset α) :
    (ball I d y).card ≤ (I.powerset.filter fun x => x.card < d).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun x => I ∩ delta x y) ?_ ?_
  · intro x hx
    have hd : (delta x y).card < d := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
      lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hd⟩
  · intro x hx z hz he
    have hx' : x ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hx).1
    have hz' : z ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hz).1
    ext i
    have hi := Finset.ext_iff.mp he i
    simp only [Finset.mem_inter, mem_delta] at hi
    have hxi : i ∈ x → i ∈ I := fun h => hx' h
    have hzi : i ∈ z → i ∈ I := fun h => hz' h
    tauto

theorem exists_far (I : Finset α) (S : Finset (Finset α)) (d : ℕ)
    (h : S.card * (I.powerset.filter fun x => x.card < d).card < 2 ^ I.card) :
    ∃ x ⊆ I, ∀ y ∈ S, d ≤ (delta x y).card := by
  classical
  have hb : (S.biUnion (ball I d)).card < I.powerset.card := by
    calc
      _ ≤ ∑ y ∈ S, (ball I d y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S, (I.powerset.filter fun x => x.card < d).card :=
        Finset.sum_le_sum fun y _ => card_ball_le I d y
      _ = S.card * (I.powerset.filter fun x => x.card < d).card := by simp
      _ < I.powerset.card := by simpa using h
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty_of_card_lt_card hb
  have hxi : x ∈ I.powerset := (Finset.mem_sdiff.mp hx).1
  have hxb : x ∉ S.biUnion (ball I d) := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, Finset.mem_powerset.mp hxi, ?_⟩
  intro y hy
  by_contra hn
  apply hxb
  exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hxi, Nat.lt_of_not_ge hn⟩⟩

theorem separator_varies (I : Finset α) (S : Finset (Finset α)) (d : ℕ)
    (f : Finset α → Bool)
    (h : S.card * (I.powerset.filter fun x => x.card < d).card < 2 ^ I.card)
    (hyes : f ∅ = true) (hno : ∀ x, (∀ y ∈ S, d ≤ (delta x y).card) → f x = false) :
    ∃ x ⊆ I, f x ≠ f ∅ := by
  obtain ⟨x, hx, hfar⟩ := exists_far I S d h
  exact ⟨x, hx, by rw [hno x hfar, hyes]; decide⟩

end EssentialInputs
