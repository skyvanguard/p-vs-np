import Lean

namespace ThresholdCircuit

abbrev Fn (α : Type) := α → Bool
abbrev Stock (α : Type) := Fn α → Prop

def Incl (S T : Stock α) : Prop := ∀ ⦃f⦄, S f → T f
def add (S : Stock α) (f : Fn α) : Stock α := fun g => S g ∨ g = f

inductive Gate (S : Stock α) : Fn α → Prop where
  | neg {f} : S f → Gate S (fun x => !(f x))
  | both {f g} : S f → S g → Gate S (fun x => f x && g x)
  | either {f g} : S f → S g → Gate S (fun x => f x || g x)

theorem Gate.mono {S T : Stock α} (h : Incl S T) {f} (g : Gate S f) :
    Gate T f := by
  cases g with
  | neg hf => exact .neg (h hf)
  | both hf hg => exact .both (h hf) (h hg)
  | either hf hg => exact .either (h hf) (h hg)

inductive Steps : Nat → Stock α → Stock α → Prop where
  | nil (S) : Steps 0 S S
  | snoc {k S T f} : Steps k S T → Gate T f → Steps (k+1) S (add T f)

theorem Steps.keeps {k : Nat} {S T : Stock α} (h : Steps k S T) : Incl S T := by
  induction h with
  | nil => exact fun _ hf => hf
  | snoc h g ih => exact fun _ hf => Or.inl (ih hf)

theorem Steps.lift {k : Nat} {S T U : Stock α} (h : Steps k S T)
    (inc : Incl S U) : ∃ V, Steps k U V ∧ Incl T V := by
  induction h with
  | nil => exact ⟨U, .nil _, inc⟩
  | @snoc k S T f h g ih =>
    obtain ⟨V, hv, hi⟩ := ih inc
    refine ⟨add V f, .snoc hv (g.mono hi), ?_⟩
    intro z hz
    cases hz with
    | inl hz => exact Or.inl (hi hz)
    | inr hz => exact Or.inr hz

theorem Steps.trans {k l : Nat} {S T U : Stock α}
    (h : Steps k S T) (g : Steps l T U) : Steps (k+l) S U := by
  induction g with
  | nil => simpa using h
  | snoc g gate ih => exact .snoc (ih h) gate

def Small (base : Stock α) (s : Nat) (f : Fn α) : Prop :=
  ∃ k, k ≤ s ∧ ∃ T, Steps k base T ∧ T f

theorem small_base {base : Stock α} {s : Nat} {f : Fn α} (h : base f) :
    Small base s f := ⟨0, Nat.zero_le _, base, .nil _, h⟩

theorem small_mono {base : Stock α} {s t : Nat} {f : Fn α}
    (h : Small base s f) (hst : s ≤ t) : Small base t f := by
  obtain ⟨k, hk, T, ht, hf⟩ := h
  exact ⟨k, Nat.le_trans hk hst, T, ht, hf⟩

theorem small_neg {base : Stock α} {s : Nat} {f : Fn α}
    (h : Small base s f) : Small base (s+1) (fun x => !(f x)) := by
  obtain ⟨k, hk, T, ht, hf⟩ := h
  exact ⟨k+1, by omega, add T _, .snoc ht (.neg hf), Or.inr rfl⟩

theorem small_binary {base : Stock α} {s : Nat} {f g : Fn α}
    (hf : Small base s f) (hg : Small base s g)
    {h : Fn α} (gate : ∀ {T : Stock α}, T f → T g → Gate T h) :
    Small base (2*s+1) h := by
  obtain ⟨k, hk, T, ht, htf⟩ := hf
  obtain ⟨l, hl, U, hu, hug⟩ := hg
  obtain ⟨V, hv, hi⟩ := hu.lift ht.keeps
  have hfV : V f := hv.keeps htf
  have hgV : V g := hi hug
  exact ⟨(k+l)+1, by omega, add V h, .snoc (ht.trans hv) (gate hfV hgV), Or.inr rfl⟩

-- Every hard function appearing in a computation has an intermediate-size witness.
theorem intermediate {base T : Stock α} {k s : Nat} (steps : Steps k base T) :
    ∀ {f}, T f → ¬ Small base s f →
      ∃ h, Small base (2*s+1) h ∧ ¬ Small base s h := by
  classical
  induction steps with
  | nil =>
    intro f hf hh
    exact False.elim (hh (small_base hf))
  | @snoc k base T g steps gate ih =>
    intro f hf hh
    cases hf with
    | inl hf => exact ih hf hh
    | inr he =>
      subst f
      by_cases hard : ∃ f, T f ∧ ¬ Small base s f
      · obtain ⟨f, hf, hn⟩ := hard
        exact ih hf hn
      · have allSmall : ∀ {f}, T f → Small base s f := by
          intro f hf
          by_cases hc : Small base s f
          · exact hc
          · exact False.elim (hard ⟨f, hf, hc⟩)
        cases gate with
        | neg hf =>
          exact ⟨_, small_mono (small_neg (allSmall hf)) (by omega), hh⟩
        | both hf hg =>
          exact ⟨_, small_binary (allSmall hf) (allSmall hg) (fun a b => .both a b), hh⟩
        | either hf hg =>
          exact ⟨_, small_binary (allSmall hf) (allSmall hg) (fun a b => .either a b), hh⟩


def pulled (u : α → β) (f : Fn β) : Fn α := fun x => f (u x)
def pulledStock (u : α → β) (S : Stock β) : Stock α :=
  fun g => ∃ f, S f ∧ g = pulled u f

theorem Gate.pull {S : Stock β} {f : Fn β} (g : Gate S f) (u : α → β) :
    Gate (pulledStock u S) (pulled u f) := by
  cases g with
  | neg hf => exact .neg ⟨_, hf, rfl⟩
  | both hf hg => exact .both ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
  | either hf hg => exact .either ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩

theorem Steps.pull {S T : Stock β} {k : Nat} (h : Steps k S T) (u : α → β) :
    ∃ V, Steps k (pulledStock u S) V ∧ ∀ f, T f → V (pulled u f) := by
  induction h with
  | nil => exact ⟨_, .nil _, fun f hf => ⟨f, hf, rfl⟩⟩
  | @snoc k S T f h g ih =>
    obtain ⟨V, hv, hi⟩ := ih
    have inc : Incl (pulledStock u T) V := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hi w hw
    refine ⟨add V (pulled u f), .snoc hv ((g.pull u).mono inc), ?_⟩
    intro z hz
    cases hz with
    | inl hz => exact Or.inl (hi z hz)
    | inr hz => exact Or.inr (congrArg (pulled u) hz)

theorem small_pull {A : Stock α} {B : Stock β} {s : Nat} {f : Fn β}
    (u : α → β) (compat : ∀ {g}, B g → A (pulled u g))
    (h : Small B s f) : Small A s (pulled u f) := by
  obtain ⟨k, hk, T, ht, hf⟩ := h
  obtain ⟨V, hv, hi⟩ := ht.pull u
  have inc : Incl (pulledStock u B) A := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact compat hw
  obtain ⟨W, hw, hw'⟩ := hv.lift inc
  exact ⟨k, hk, W, hw, hw' (hi f hf)⟩

-- Oracle calls may use any of the maps in M. Compatibility with the
-- input stock is stated separately in the simulation theorem.
inductive OSteps (M : (α → β) → Prop) (f : Fn β) :
    Nat → Nat → Stock α → Stock α → Prop where
  | nil (S) : OSteps M f 0 0 S S
  | normal {q r S T g} : OSteps M f q r S T → Gate T g →
      OSteps M f (q+1) r S (add T g)
  | query {q r S T} (u : α → β) : OSteps M f q r S T → M u →
      OSteps M f q (r+1) S (add T (pulled u f))

theorem simulate {A : Stock α} {B : Stock β} {M : (α → β) → Prop}
    {f : Fn β} {q r d : Nat} {T : Stock α}
    (h : OSteps M f q r A T) (hf : Small B d f)
    (compat : ∀ u, M u → ∀ {g}, B g → A (pulled u g)) :
    ∃ l, l ≤ q+r*d ∧ ∃ V, Steps l A V ∧ Incl T V := by
  induction h with
  | nil => exact ⟨0, Nat.zero_le _, _, .nil _, fun _ hz => hz⟩
  | @normal q r S T g h gate ih =>
    obtain ⟨l, hl, V, hv, hi⟩ := ih compat
    refine ⟨l+1, ?_, add V g, .snoc hv (gate.mono hi), ?_⟩
    · omega
    · intro z hz
      cases hz with
      | inl hz => exact Or.inl (hi hz)
      | inr hz => exact Or.inr hz
  | @query q r S T u h hu ih =>
    obtain ⟨l, hl, V, hv, hi⟩ := ih compat
    obtain ⟨j, hj, W, hw, hwf⟩ := small_pull u (compat u hu) hf
    obtain ⟨Z, hz, hi'⟩ := hw.lift hv.keeps
    refine ⟨l+j, ?_, Z, hv.trans hz, ?_⟩
    · simp only [Nat.succ_mul]
      omega
    · intro z hh
      cases hh with
      | inl hh => exact hz.keeps (hi hh)
      | inr hh => subst z; exact hi' hwf

theorem no_local_reduction {A : Stock α} {B : Stock β}
    {M : (α → β) → Prop} (s t q r : Nat)
    (compat : ∀ u, M u → ∀ {g}, B g → A (pulled u g))
    (hard : ∃ l U f, Steps l B U ∧ U f ∧ ¬ Small B s f)
    (out : Fn β → Fn α)
    (program : ∀ f, ∃ T, OSteps M f q r A T ∧ T (out f))
    (bound : q+r*(2*s+1) ≤ t) :
    ¬ (∀ f, Small B (2*s+1) f → (Small B s f ↔ Small A t (out f))) := by
  obtain ⟨l, U, f, hs, hf, hh⟩ := hard
  obtain ⟨g, hg, hng⟩ := intermediate hs hf hh
  intro preserves
  obtain ⟨T, ht, htg⟩ := program g
  obtain ⟨j, hj, V, hv, hi⟩ := simulate ht hg compat
  have hout : Small A t (out g) := ⟨j, Nat.le_trans hj bound, V, hv, hi htg⟩
  exact hng ((preserves g hg).mpr hout)

theorem small_zero {base : Stock α} {f : Fn α} : Small base 0 f ↔ base f := by
  constructor
  · rintro ⟨k, hk, T, ht, hf⟩
    have : k = 0 := by omega
    subst k
    cases ht
    exact hf
  · exact small_base

def twoBitBase : Stock (Bool × Bool) := fun f =>
  f = (fun _ => false) ∨ f = (fun _ => true) ∨ f = Prod.fst ∨ f = Prod.snd

def twoBitAnd : Fn (Bool × Bool) := fun x => x.1 && x.2

theorem and_not_base : ¬ twoBitBase twoBitAnd := by
  intro h
  rcases h with h | h | h | h
  · have e := congrFun h (true, true)
    simp [twoBitAnd] at e
  · have e := congrFun h (false, false)
    simp [twoBitAnd] at e
  · have e := congrFun h (true, false)
    simp [twoBitAnd] at e
  · have e := congrFun h (false, true)
    simp [twoBitAnd] at e

theorem two_bit_hard :
    ∃ l U f, Steps l twoBitBase U ∧ U f ∧ ¬ Small twoBitBase 0 f := by
  have hf : twoBitBase Prod.fst := Or.inr (Or.inr (Or.inl rfl))
  have hg : twoBitBase Prod.snd := Or.inr (Or.inr (Or.inr rfl))
  refine ⟨1, add twoBitBase twoBitAnd, twoBitAnd, ?_, Or.inr rfl, ?_⟩
  · exact .snoc (.nil _) (.both hf hg)
  · exact fun h => and_not_base (small_zero.mp h)

#print axioms intermediate
#print axioms simulate
#print axioms no_local_reduction
#print axioms two_bit_hard

end ThresholdCircuit
