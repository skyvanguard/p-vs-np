-- Cota inferior de arboles de decision para PARITY.
-- Teorema: si un arbol de decision calcula la paridad de una lista
-- de variables distintas, su profundidad es al menos el numero de
-- variables. Modelo restringido (no es P vs NP), primer escalon
-- formal hacia cotas inferiores de circuitos.

import Mathlib

import Formalization.CookLevinDefs

import Formalization.DecisionTreeDefs

namespace PvsNP

theorem parityList_nil (a : Nat → Bool) : parityList [] a = false := rfl

theorem parityList_cons (v : Nat) (vars : List Nat) (a : Nat → Bool) :
    parityList (v :: vars) a = (a v != parityList vars a) := rfl

theorem bne_comm (x y : Bool) : (x != y) = (y != x) := by cases x <;> cases y <;> rfl

theorem bne_assoc (x y z : Bool) : ((x != y) != z) = (x != (y != z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem bne_false (x : Bool) : (x != false) = x := by cases x <;> rfl

theorem parityList_erase {vars : List Nat} {v : Nat} (hv : v ∈ vars)
    (hnd : vars.Nodup) (a : Nat → Bool) :
    parityList vars a = (a v != parityList (vars.erase v) a) := by
  induction vars with
  | nil => simp at hv
  | cons w ws ih =>
      by_cases hEq : w = v
      · subst hEq
        simp [parityList_cons]
      · have hmem : v ∈ ws := by
          rw [List.mem_cons] at hv
          rcases hv with rfl | hmem
          · exact absurd rfl hEq
          · exact hmem
        have hnd' : ws.Nodup := List.Nodup.of_cons hnd
        have herase : (w :: ws).erase v = w :: ws.erase v := by rw [List.erase_cons]; simp [hEq]
        rw [parityList_cons, herase, parityList_cons, ih hmem hnd']
        rw [bne_comm (a w), bne_assoc, bne_comm (parityList (ws.erase v) a)]

theorem parityList_update_of_not_mem {vars : List Nat} {v : Nat} (hv : v ∉ vars)
    (a : Nat → Bool) (b : Bool) :
    parityList vars (Function.update a v b) = parityList vars a := by
  induction vars with
  | nil => rfl
  | cons w ws ih =>
      have hw : v ≠ w := by
        rw [List.mem_cons] at hv
        push_neg at hv
        exact hv.1
      have hws : v ∉ ws := by
        rw [List.mem_cons] at hv
        push_neg at hv
        exact hv.2
      rw [parityList_cons, parityList_cons, Function.update_of_ne (Ne.symm hw), ih hws]

/-- Variables consultadas a lo largo del camino que toma la asignacion a. -/
theorem DTree.tracePath_length_le_depth (tree : DTree) (a : Nat → Bool) :
    (DTree.tracePath tree a).length ≤ DTree.depth tree := by
  induction tree generalizing a with
  | leaf b => simp [DTree.tracePath, DTree.depth]
  | node v l r ih_l ih_r =>
      by_cases h : a v = true
      · have h1 := ih_l a
        simp [DTree.tracePath, h, DTree.depth, List.length_cons]
        omega
      · have h1 := ih_r a
        simp [DTree.tracePath, h, DTree.depth, List.length_cons]
        omega

theorem DTree.eval_eq_of_agree {tree : DTree} {a a' : Nat → Bool}
    (h : ∀ v ∈ DTree.tracePath tree a, a v = a' v) : DTree.eval tree a = DTree.eval tree a' := by
  induction tree generalizing a a' with
  | leaf b => rfl
  | node v l r ih_l ih_r =>
      by_cases h1 : a v = true
      · have hv : a v = a' v := h v (by simp [DTree.tracePath, h1])
        have h2 : a' v = true := by rw [← hv]; exact h1
        simp only [DTree.eval, h1, h2]
        apply ih_l
        intro w hw
        apply h
        simp only [DTree.tracePath, h1]
        exact List.mem_cons_of_mem _ hw
      · have h2 : a v = false := by cases h' : a v <;> simp_all
        have hv : a v = a' v := h v (by simp [DTree.tracePath, h2])
        have h2' : a' v = false := by
          cases h' : a' v with
          | true => rw [← hv] at h'; simp_all
          | false => rfl
        simp only [DTree.eval, h2, h2']
        apply ih_r
        intro w hw
        apply h
        simp only [DTree.tracePath, h2]
        exact List.mem_cons_of_mem _ hw

theorem subset_length_le {s l : List Nat} (hnd : s.Nodup) (h : s ⊆ l) :
    s.length ≤ l.length := by
  induction s generalizing l with
  | nil => simp
  | cons v vs ih =>
      rw [List.nodup_cons] at hnd
      have hmem : v ∈ l := h (by simp)
      have hsub : vs ⊆ l.erase v := by
        intro w hw
        have hw_l : w ∈ l := h (by simp [hw])
        have hne : w ≠ v := by
          intro heq; rw [heq] at hw; exact hnd.1 hw
        simp [List.erase, hne, hw_l]
      have hlen : (l.erase v).length + 1 = l.length := by
        have hpos : 0 < l.length := by cases l with | nil => simp at hmem | cons _ _ => simp
        rw [List.length_erase, if_pos hmem]
        omega
      have hle := ih hnd.2 hsub
      rw [List.length_cons]
      omega

/-- Si el arbol calcula la paridad de vars, su profundidad es al
    menos el numero de variables (argumento adversario: un camino
    que no consulta alguna variable no puede distinguir dos
    asignaciones que solo difieren en ella). -/
theorem not_mem_erase_self {vars : List Nat} (hnd : vars.Nodup) {v : Nat} :
    v ∉ vars.erase v := by
  induction vars with
  | nil => simp
  | cons w ws ih =>
      rw [List.nodup_cons] at hnd
      by_cases hEq : w = v
      · subst hEq; simp [List.erase, hnd.1]
      · have h1 : (w :: ws).erase v = w :: ws.erase v := by
          rw [List.erase_cons]; simp [hEq]
        simp [h1, ih hnd.2, Ne.symm hEq]
theorem depth_ge_length_of_parity {vars : List Nat} (hnd : vars.Nodup)
    {tree : DTree} (h : ∀ a, DTree.eval tree a = parityList vars a) :
    vars.length ≤ DTree.depth tree := by
  by_contra hlt
  push_neg at hlt
  have hpath := DTree.tracePath_length_le_depth tree (fun _ => false)
  have hsub : vars ⊆ DTree.tracePath tree (fun _ => false) := by
    by_contra hnot
    have hex : ∃ v ∈ vars, v ∉ DTree.tracePath tree (fun _ => false) := by
      by_contra hcon
      push_neg at hcon
      exact hnot (by intro v hv; exact hcon v hv)
    obtain ⟨v, hv, hvP⟩ := hex
    have ha := h (fun _ => false)
    have ha' := h (Function.update (fun _ => false) v true)
    have heval : DTree.eval tree (fun _ => false) =
        DTree.eval tree (Function.update (fun _ => false) v true) := by
      refine DTree.eval_eq_of_agree ?_
      intro w hw
      by_cases hEq : w = v
      · subst hEq; exact absurd hw hvP
      · simp [Function.update, hEq]
    have hpar : parityList vars (Function.update (fun _ => false) v true) ≠
        parityList vars (fun _ => false) := by
      rw [parityList_erase hv hnd, parityList_erase hv hnd]
      simp [Function.update_self]
      have hvErase : v ∉ vars.erase v := not_mem_erase_self hnd
      rw [parityList_update_of_not_mem hvErase (fun _ => false) true]
    rw [heval] at ha
    exact hpar (ha.symm.trans ha').symm
  have hlen : vars.length ≤ (DTree.tracePath tree (fun _ => false)).length :=
    subset_length_le hnd hsub
  omega

end PvsNP
