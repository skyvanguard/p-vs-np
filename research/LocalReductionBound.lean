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

theorem randomized_bound {K : Type*} [Fintype K]
    (B : J → Finset I) (R : K → O → Finset I) (D : K → J → Finset O)
    (good : K → J → Prop) [DecidableRel good] (d a : ℕ)
    (disj : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hit : ∀ r j o, o ∈ D r j → ∃ i, i ∈ B j ∧ i ∈ R r o)
    (lower : ∀ r j, good r j → d ≤ (D r j).card)
    (success : ∀ j, a ≤ ((Finset.univ : Finset K).filter (fun r => good r j)).card) :
    Fintype.card J * a * d ≤ ∑ r : K, ∑ o : O, (R r o).card := by
  classical
  have one (r : K) :
      ((Finset.univ : Finset J).filter (fun j => good r j)).card * d ≤
        ∑ o : O, (R r o).card := by
    have h := distance_bound (fun j : {j : J // good r j} => B j.val) (R r)
      (fun j : {j : J // good r j} => D r j.val) d
      (fun j k hn => disj (fun he => hn (Subtype.ext he)))
      (fun j o ho => hit r j.val o ho) (fun j => lower r j.val j.property)
    simpa [Fintype.card_subtype] using h
  have count :
      (∑ r : K, ((Finset.univ : Finset J).filter (fun j => good r j)).card) =
        ∑ j : J, ((Finset.univ : Finset K).filter (fun r => good r j)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  calc
    Fintype.card J * a * d = (∑ _j : J, a) * d := by simp
    _ ≤ (∑ j : J, ((Finset.univ : Finset K).filter (fun r => good r j)).card) * d :=
      Nat.mul_le_mul_right d (Finset.sum_le_sum (fun j _ => success j))
    _ = ∑ r : K, ((Finset.univ : Finset J).filter (fun j => good r j)).card * d := by
      rw [← count, Finset.sum_mul]
    _ ≤ ∑ r : K, ∑ o : O, (R r o).card := Finset.sum_le_sum (fun r _ => one r)

theorem two_sided_bound {K : Type*} [Fintype K] [DecidableEq K]
    (B : J → Finset I) (R : K → O → Finset I) (D : K → J → Finset O)
    (P : Finset K) (Q : J → Finset K) (d p q : ℕ)
    (disj : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hit : ∀ r j o, o ∈ D r j → ∃ i, i ∈ B j ∧ i ∈ R r o)
    (lower : ∀ r j, r ∈ P → r ∈ Q j → d ≤ (D r j).card)
    (positive : p ≤ P.card) (negative : ∀ j, q ≤ (Q j).card) :
    Fintype.card J * (p + q - Fintype.card K) * d ≤ ∑ r : K, ∑ o : O, (R r o).card := by
  classical
  apply randomized_bound B R D (fun r j => r ∈ P ∧ r ∈ Q j) d
    (p + q - Fintype.card K) disj hit (fun r j h => lower r j h.1 h.2)
  intro j
  have h := Finset.card_union_add_card_inter P (Q j)
  have hu : (P ∪ Q j).card ≤ Fintype.card K := Finset.card_le_univ _
  have he : (Finset.univ.filter (fun r => r ∈ P ∧ r ∈ Q j)) = P ∩ Q j := by
    ext r
    simp
  rw [he]
  have hq := negative j
  omega

inductive QueryTree (α : Type*) where
  | leaf : Bool → QueryTree α
  | ask : α → (Bool → QueryTree α) → QueryTree α

namespace QueryTree

def eval : QueryTree I → (I → Bool) → Bool
  | .leaf b, _ => b
  | .ask i next, x => eval (next (x i)) x

def queries [DecidableEq I] : QueryTree I → (I → Bool) → Finset I
  | .leaf _, _ => ∅
  | .ask i next, x => insert i (queries (next (x i)) x)

def depth : QueryTree I → ℕ
  | .leaf _ => 0
  | .ask _ next => 1 + max (depth (next false)) (depth (next true))

omit [Fintype I] in
theorem agrees [DecidableEq I] (tree : QueryTree I) (x y : I → Bool)
    (h : ∀ i ∈ tree.queries x, x i = y i) : tree.eval x = tree.eval y := by
  induction tree with
  | leaf b => rfl
  | ask i next ih =>
    have hi : x i = y i := h i (by simp [queries])
    simp only [eval, ← hi]
    apply ih (x i)
    intro j hj
    exact h j (by simp [queries, hj])

omit [Fintype I] in
theorem query_card [DecidableEq I] (tree : QueryTree I) (x : I → Bool) :
    (tree.queries x).card ≤ tree.depth := by
  induction tree with
  | leaf b => simp [queries, depth]
  | ask i next ih =>
    have h : (next (x i)).depth ≤ max (next false).depth (next true).depth := by
      cases x i <;> simp
    simpa only [queries, depth] using
      (le_trans (Finset.card_insert_le i ((next (x i)).queries x))
        (show ((next (x i)).queries x).card + 1 ≤
          1 + max (next false).depth (next true).depth by
            have := ih (x i)
            omega))

end QueryTree

omit [Fintype I] [Fintype O] in
theorem query_hit [DecidableEq I] (tree : QueryTree I) (x : I → Bool) (b : Finset I)
    (changed : tree.eval x ≠ tree.eval (flip x b)) :
    ∃ i, i ∈ b ∧ i ∈ tree.queries x := by
  classical
  by_contra hn
  apply changed
  apply QueryTree.agrees
  intro i hi
  have hib : i ∉ b := fun hb => hn ⟨i, hb, hi⟩
  simp [flip, hib]

theorem adaptive_bound [DecidableEq I] [DecidableEq O]
    (trees : O → QueryTree I) (x : I → Bool) (B : J → Finset I) (d t : ℕ)
    (disj : Pairwise (fun j k => Disjoint (B j) (B k)))
    (depth : ∀ o, (trees o).depth ≤ t)
    (lower : ∀ j, d ≤ ((Finset.univ : Finset O).filter
      (fun o => (trees o).eval x ≠ (trees o).eval (flip x (B j)))).card) :
    Fintype.card J * d ≤ Fintype.card O * t := by
  classical
  exact uniform_bound B (fun o => (trees o).queries x)
    (fun j => Finset.univ.filter
      (fun o => (trees o).eval x ≠ (trees o).eval (flip x (B j)))) d t disj
    (fun j o ho => query_hit (trees o) x (B j) (Finset.mem_filter.mp ho).2)
    lower (fun o => le_trans ((trees o).query_card x) (depth o))

def SwitchSat (z : I → Bool) : Prop :=
  ∃ y : I → Bool, ∀ i, y i = true ∧
    (y i = false ∨ (if z i then y i else !(y i)) = true)

omit [Fintype I] in
theorem switch_sat_iff (z : I → Bool) : SwitchSat z ↔ ∀ i, z i = true := by
  constructor
  · rintro ⟨y, hy⟩ i
    obtain ⟨h1, h2⟩ := hy i
    cases hz : z i <;> simp_all
  · intro hz
    refine ⟨fun _ => true, ?_⟩
    intro i
    simp [hz i]

omit [Fintype I] in
theorem switch_sat_flip [DecidableEq I] (i : I) :
    ¬ SwitchSat (flip (fun _ : I => true) {i}) := by
  intro h
  have := (switch_sat_iff _).mp h i
  simp [flip] at this

end LocalReductionBound
