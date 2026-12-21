import Mathlib

/-! Disjoint input blocks limit the distance produced by local output coordinates. -/

namespace LocalReductionBound

variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

theorem distance_bound (B : J → Finset I) (R : O → Finset I)
    (D : J → Finset O) (d : ℕ)
    (disj : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hit : ∀ j o, o ∈ D j → ∃ i, i ∈ B j ∧ i ∈ R o)
    (lower : ∀ j, d ≤ (D j).card) :
    Fintype.card J * d ≤ ∑ o, (R o).card := by
  classical
  have column (o : O) :
      ((Finset.univ : Finset J).filter (fun j => o ∈ D j)).card ≤ (R o).card := by
    let f : {j : J // o ∈ D j} → {i : I // i ∈ R o} :=
      fun j => ⟨(hit j.val o j.property).choose, (hit j.val o j.property).choose_spec.2⟩
    have hf : Function.Injective f := by
      intro j k h
      apply Subtype.ext
      by_contra hn
      have hj := (hit j.val o j.property).choose_spec.1
      have hk := (hit k.val o k.property).choose_spec.1
      have he : (hit j.val o j.property).choose = (hit k.val o k.property).choose :=
        congrArg Subtype.val h
      exact Finset.disjoint_left.mp (disj hn) hj (he ▸ hk)
    simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f hf
  calc
    Fintype.card J * d = ∑ _j : J, d := by simp
    _ ≤ ∑ j : J, (D j).card := Finset.sum_le_sum (fun j _ => lower j)
    _ = ∑ o : O, ((Finset.univ : Finset J).filter (fun j => o ∈ D j)).card := by
      have row (j : J) : (D j).card = ∑ o : O, if o ∈ D j then 1 else 0 := by simp
      simp_rw [row, Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ o : O, (R o).card := Finset.sum_le_sum (fun o _ => column o)

def flip [DecidableEq I] (x : I → Bool) (b : Finset I) : I → Bool :=
  fun i => if i ∈ b then !(x i) else x i

omit [Fintype I] [Fintype O] in
theorem local_hit [DecidableEq I] (G : (I → Bool) → O → Bool)
    (R : O → Finset I)
    (locality : ∀ o x y, (∀ i ∈ R o, x i = y i) → G x o = G y o)
    (x : I → Bool) (b : Finset I) (o : O)
    (changed : G x o ≠ G (flip x b) o) :
    ∃ i, i ∈ b ∧ i ∈ R o := by
  classical
  by_contra hn
  apply changed
  apply locality
  intro i hi
  have hib : i ∉ b := fun hb => hn ⟨i, hb, hi⟩
  simp [flip, hib]

theorem uniform_bound (B : J → Finset I) (R : O → Finset I)
    (D : J → Finset O) (d t : ℕ)
    (disj : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hit : ∀ j o, o ∈ D j → ∃ i, i ∈ B j ∧ i ∈ R o)
    (lower : ∀ j, d ≤ (D j).card) (arity : ∀ o, (R o).card ≤ t) :
    Fintype.card J * d ≤ Fintype.card O * t := by
  classical
  calc
    Fintype.card J * d ≤ ∑ o, (R o).card := distance_bound B R D d disj hit lower
    _ ≤ ∑ _o : O, t := Finset.sum_le_sum (fun o _ => arity o)
    _ = Fintype.card O * t := by simp

end LocalReductionBound
