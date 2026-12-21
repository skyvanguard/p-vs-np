import Lean

namespace ThresholdFormula

inductive Form (n : Nat) where
  | var : Fin n → Form n
  | bit : Bool → Form n
  | neg : Form n → Form n
  | both : Form n → Form n → Form n
  | either : Form n → Form n → Form n

def eval : Form n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .bit b, _ => b
  | .neg p, x => !(eval p x)
  | .both p q, x => eval p x && eval q x
  | .either p q, x => eval p x || eval q x

def size : Form n → Nat
  | .var _ | .bit _ => 0
  | .neg p => size p + 1
  | .both p q | .either p q => size p + size q + 1

def Same (p q : Form n) : Prop := ∀ x, eval p x = eval q x

def Cheap (s : Nat) (p : Form n) : Prop :=
  ∃ q : Form n, size q ≤ s ∧ Same q p

def Interval (n s : Nat) : Prop :=
  ∃ q : Form n, s < size q ∧ size q ≤ 2*s + 1 ∧ ¬ Cheap s q

theorem cheap_self (p : Form n) (h : size p ≤ s) : Cheap s p :=
  ⟨p, h, fun _ => rfl⟩

theorem cheap_of_same {p q : Form n} (h : Same p q) (hp : Cheap s p) : Cheap s q := by
  obtain ⟨r, hr, he⟩ := hp
  exact ⟨r, hr, fun x => (he x).trans (h x)⟩

theorem interval_of_hard_bounded {p : Form n} (hp : ¬ Cheap s p)
    (hb : size p ≤ 2*s+1) : Interval n s := by
  have hl : s < size p := by
    exact Nat.lt_of_not_ge (fun hh => hp (cheap_self p hh))
  exact ⟨p, hl, hb, hp⟩

theorem unary_step (op : Form n → Form n)
    (hs : ∀ p, size (op p) = size p + 1)
    (he : ∀ {p q}, Same p q → Same (op p) (op q))
    (p : Form n) (ih : ¬ Cheap s p → Interval n s)
    (hp : ¬ Cheap s (op p)) : Interval n s := by
  classical
  by_cases h : Cheap s p
  · obtain ⟨q, hq, heq⟩ := h
    have hhard : ¬ Cheap s (op q) := by
      intro hh
      exact hp (cheap_of_same (he heq) hh)
    apply interval_of_hard_bounded hhard
    rw [hs]
    omega
  · exact ih h

theorem binary_step (op : Form n → Form n → Form n)
    (hs : ∀ p q, size (op p q) = size p + size q + 1)
    (he : ∀ {p p' q q'}, Same p p' → Same q q' → Same (op p q) (op p' q'))
    (p q : Form n) (ip : ¬ Cheap s p → Interval n s)
    (iq : ¬ Cheap s q → Interval n s)
    (hp : ¬ Cheap s (op p q)) : Interval n s := by
  classical
  by_cases h : Cheap s p
  · by_cases h' : Cheap s q
    · obtain ⟨p', h1, e1⟩ := h
      obtain ⟨q', h2, e2⟩ := h'
      have hh : ¬ Cheap s (op p' q') := by
        intro hc
        exact hp (cheap_of_same (he e1 e2) hc)
      apply interval_of_hard_bounded hh
      rw [hs]
      omega
    · exact iq h'
  · exact ip h

theorem hard_has_intermediate (p : Form n) (hp : ¬ Cheap s p) : Interval n s := by
  induction p with
  | var i => exact False.elim (hp (cheap_self (.var i) (by simp [size])))
  | bit b => exact False.elim (hp (cheap_self (.bit b) (by simp [size])))
  | neg p ih =>
    apply unary_step Form.neg (fun _ => rfl) (fun e x => congrArg Bool.not (e x)) p ih hp
  | both p q ip iq =>
    apply binary_step Form.both (fun _ _ => rfl)
      (fun e e' x => by simp only [eval]; rw [e x, e' x]) p q ip iq hp
  | either p q ip iq =>
    apply binary_step Form.either (fun _ _ => rfl)
      (fun e e' x => by simp only [eval]; rw [e x, e' x]) p q ip iq hp


def rename (f : Fin n → Fin m) : Form n → Form m
  | .var i => .var (f i)
  | .bit b => .bit b
  | .neg p => .neg (rename f p)
  | .both p q => .both (rename f p) (rename f q)
  | .either p q => .either (rename f p) (rename f q)

theorem size_rename (f : Fin n → Fin m) (p : Form n) :
    size (rename f p) = size p := by
  induction p <;> simp_all [rename, size]

theorem eval_rename (f : Fin n → Fin m) (p : Form n) (x : Fin m → Bool) :
    eval (rename f p) x = eval p (fun i => x (f i)) := by
  induction p <;> simp_all [rename, eval]

-- Each oracle call receives input wires selected from the outer inputs.
inductive OracleForm (m n : Nat) where
  | var : Fin m → OracleForm m n
  | bit : Bool → OracleForm m n
  | call : (Fin n → Fin m) → OracleForm m n
  | neg : OracleForm m n → OracleForm m n
  | both : OracleForm m n → OracleForm m n → OracleForm m n
  | either : OracleForm m n → OracleForm m n → OracleForm m n

def oracleEval (f : Form n) : OracleForm m n → (Fin m → Bool) → Bool
  | .var i, x => x i
  | .bit b, _ => b
  | .call π, x => eval f (fun i => x (π i))
  | .neg p, x => !(oracleEval f p x)
  | .both p q, x => oracleEval f p x && oracleEval f q x
  | .either p q, x => oracleEval f p x || oracleEval f q x

def plain : OracleForm m n → Nat
  | .var _ | .bit _ | .call _ => 0
  | .neg p => plain p + 1
  | .both p q | .either p q => plain p + plain q + 1

def calls : OracleForm m n → Nat
  | .var _ | .bit _ => 0
  | .call _ => 1
  | .neg p => calls p
  | .both p q | .either p q => calls p + calls q

def expand (f : Form n) : OracleForm m n → Form m
  | .var i => .var i
  | .bit b => .bit b
  | .call π => rename π f
  | .neg p => .neg (expand f p)
  | .both p q => .both (expand f p) (expand f q)
  | .either p q => .either (expand f p) (expand f q)

theorem eval_expand (f : Form n) (a : OracleForm m n) (x : Fin m → Bool) :
    eval (expand f a) x = oracleEval f a x := by
  induction a <;> simp_all [expand, oracleEval, eval, eval_rename]

theorem size_expand (f : Form n) (a : OracleForm m n) :
    size (expand f a) = plain a + calls a * size f := by
  induction a <;> simp_all [expand, size, plain, calls, size_rename, Nat.add_mul] <;> omega

theorem local_obstruction (a : OracleForm m n) (s t : Nat)
    (hard : ∃ p : Form n, ¬ Cheap s p)
    (bound : plain a + calls a * (2*s+1) ≤ t) :
    ¬ (∀ p : Form n, Cheap s p ↔ Cheap t (expand p a)) := by
  obtain ⟨p, hp⟩ := hard
  obtain ⟨q, _, hq, hhard⟩ := hard_has_intermediate p hp
  intro preserves
  apply hhard
  apply (preserves q).mpr
  apply cheap_self
  rw [size_expand]
  have hm : calls a * size q ≤ calls a * (2*s+1) := Nat.mul_le_mul_left _ hq
  omega

#print axioms hard_has_intermediate
#print axioms local_obstruction
end ThresholdFormula
