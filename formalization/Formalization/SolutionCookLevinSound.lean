-- Sonoridad de Cook-Levin: de una asignacion satisfactoria
-- extraer una traza aceptante. Complementa encode_sat_of_acceptingTrace.

import Formalization.CookLevinDefs
import Formalization.SolutionCookLevin

import Formalization.SoundCookLevinDefs

namespace PvsNP

theorem exactlyOne_unique_of_eval {a : Nat → Bool} {vars : List Nat}
    (h : evalFormula a (exactlyOne vars) = true) :
    (∃ v ∈ vars, a v = true) ∧
    ∀ v ∈ vars, ∀ w ∈ vars, a v = true → a w = true → v = w := by
  have hall := evalFormula_true_forall h
  have hato : evalClause a (vars.map (fun v => (v, true))) = true :=
    hall _ (by simp [exactlyOne])
  have hex : ∃ v ∈ vars, a v = true := by
    obtain ⟨l, hl, hlval⟩ := evalClause_eq_true_iff.mp hato
    rw [List.mem_map] at hl
    obtain ⟨v, hv, rfl⟩ := hl
    exact ⟨v, hv, by simpa [evalLit] using hlval⟩
  refine ⟨hex, ?_⟩
  intro v hv w hw htv htw
  by_cases hne : v = w
  · exact hne
  · exfalso
    have hpair : [(v, false), (w, false)] ∈ exactlyOne vars ∨ [(w, false), (v, false)] ∈ exactlyOne vars := by
      by_cases hlt : v < w
      · left
        unfold exactlyOne
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        exact ⟨v, hv, by
          rw [List.mem_map]
          exact ⟨w, by rw [List.mem_filter]; exact ⟨hw, by simpa using hlt⟩, rfl⟩⟩
      · right
        unfold exactlyOne
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        exact ⟨w, hw, by
          rw [List.mem_map]
          exact ⟨v, by rw [List.mem_filter]; exact ⟨hv, by simpa using (by omega : w < v)⟩, rfl⟩⟩
    rcases hpair with hpair | hpair
    · have hcl := hall _ hpair
      simp [evalClause, evalLit, htv, htw] at hcl
    · have hcl := hall _ hpair
      simp [evalClause, evalLit, htv, htw] at hcl

theorem stateClauses_evalFormula {a : Nat → Bool} {M : Machine} {T t : Nat}
    (h : evalFormula a (stateClauses M T) = true) (ht : t ≤ T) :
    evalFormula a (exactlyOne (M.states.map (stateVar M t))) = true := by
  apply evalFormula_true_of_forall
  intro cl hcl
  exact evalFormula_true_forall h _ (by
    unfold stateClauses
    exact List.mem_flatMap.mpr ⟨t, by rw [List.mem_range]; omega, hcl⟩)

theorem headClauses_evalFormula {a : Nat → Bool} {M : Machine} {input : List Symbol}
    {T t : Nat} (h : evalFormula a (headClauses M input T) = true) (ht : t ≤ T) :
    evalFormula a (exactlyOne ((List.range (Pmax input T)).map (headVar M input T t))) = true := by
  apply evalFormula_true_of_forall
  intro cl hcl
  exact evalFormula_true_forall h _ (by
    unfold headClauses
    exact List.mem_flatMap.mpr ⟨t, by rw [List.mem_range]; omega, hcl⟩)

theorem symClauses_evalFormula {a : Nat → Bool} {M : Machine} {input : List Symbol}
    {T t p : Nat} (h : evalFormula a (symClauses M input T) = true)
    (ht : t ≤ T) (hp : p < Pmax input T) :
    evalFormula a (exactlyOne (M.symbols.map (symVar M input T t p))) = true := by
  apply evalFormula_true_of_forall
  intro cl hcl
  exact evalFormula_true_forall h _ (by
    unfold symClauses
    exact List.mem_flatMap.mpr ⟨t, by rw [List.mem_range]; omega,
      List.mem_flatMap.mpr ⟨p, by rw [List.mem_range]; exact hp, hcl⟩⟩)

/-- Extraccion de estado, cabezal y cinta desde una asignacion
    satisfactoria. Se elige un testigo por tiempo con Classical.skolem
    y se prueban existencia y unicidad desde las familias exactlyOne. -/
theorem updateTape_length (tape : List Symbol) (p : Nat) (s : Symbol) :
    (updateTape tape p s).length = max tape.length (p + 1) := by
  induction tape generalizing p with
  | nil => induction p with
    | zero => rfl
    | succ p ih => simp [updateTape, ih]
  | cons x xs ih => cases p with
    | zero => simp [updateTape]
    | succ p => simp [updateTape, ih]

theorem tapeOf_length (M : Machine) (input : List Symbol) (T : Nat) (trace : Nat → Config)
    (symAt : Nat → Nat → Symbol) (t : Nat) :
    ((List.range (Pmax input T)).map (symAt t)).length = Pmax input T := by simp

theorem encode_sat_imp_acceptingTrace {M : Machine} (hM : M.Valid)
    {input : List Symbol} (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat}
    {a : Nat → Bool} (ha : evalFormula a (encode M input T) = true) :
    AcceptingTrace M input T := by
  have hparts : evalFormula a (stateClauses M T) = true ∧
      evalFormula a (headClauses M input T) = true ∧
      evalFormula a (symClauses M input T) = true ∧
      evalFormula a (initialClauses M input T) = true ∧
      evalFormula a (acceptClauses M T) = true ∧
      evalFormula a (transitionClauses M input T) = true ∧
      evalFormula a (frameClauses M input T) = true ∧
      evalFormula a (headContinuityClauses M input T) = true := by
    unfold encode at ha
    rw [evalFormula_append, evalFormula_append, evalFormula_append, evalFormula_append,
      evalFormula_append, evalFormula_append, evalFormula_append] at ha
    simp only [Bool.and_eq_true] at ha
    exact ⟨ha.1.1.1.1.1.1.1, ha.1.1.1.1.1.1.2, ha.1.1.1.1.1.2, ha.1.1.1.1.2, ha.1.1.1.2, ha.1.1.2, ha.1.2, ha.2⟩
  obtain ⟨hstate, hhead, hsym, hinit, haccept, htrans, hframe, hcont⟩ := hparts
  have hex_state : ∀ t, ∃ q, (t ≤ T → q ∈ M.states ∧ a (stateVar M t q) = true) ∧
      (∀ q', t ≤ T → q' ∈ M.states → a (stateVar M t q') = true → q' = q) := by
    intro t
    by_cases ht : t ≤ T
    · obtain ⟨⟨v, hv, htrue⟩, huniq⟩ := exactlyOne_unique_of_eval (stateClauses_evalFormula hstate ht)
      rw [List.mem_map] at hv
      obtain ⟨q, hq, rfl⟩ := hv
      refine ⟨q, fun _ => ⟨hq, htrue⟩, ?_⟩
      intro q' _ hq' htrue'
      have hEq := huniq (stateVar M t q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
        (stateVar M t q') (List.mem_map.mpr ⟨q', hq', rfl⟩) htrue htrue'
      exact ((stateVar_inj (Machine.state_lt hM hq) (Machine.state_lt hM hq') hEq).2).symm
    · exact ⟨0, fun h => absurd h ht, fun q' htle _ _ => absurd htle ht⟩
  obtain ⟨stateAt, hstateAt⟩ := Classical.skolem.mp hex_state
  have hex_head : ∀ t, ∃ p, (t ≤ T → p < Pmax input T ∧ a (headVar M input T t p) = true) ∧
      (∀ p', t ≤ T → p' < Pmax input T → a (headVar M input T t p') = true → p' = p) := by
    intro t
    by_cases ht : t ≤ T
    · obtain ⟨⟨v, hv, htrue⟩, huniq⟩ := exactlyOne_unique_of_eval (headClauses_evalFormula hhead ht)
      rw [List.mem_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      rw [List.mem_range] at hp
      refine ⟨p, fun _ => ⟨hp, htrue⟩, ?_⟩
      intro p' _ hp' htrue'
      have hEq := huniq (headVar M input T t p) (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
        (headVar M input T t p') (List.mem_map.mpr ⟨p', List.mem_range.mpr hp', rfl⟩) htrue htrue'
      exact ((headVar_inj hp hp' hEq).2).symm
    · exact ⟨0, fun h => absurd h ht, fun p' htle _ _ => absurd htle ht⟩
  obtain ⟨headAt, hheadAt⟩ := Classical.skolem.mp hex_head
  have hex_sym : ∀ t p, ∃ s, (t ≤ T → p < Pmax input T → s ∈ M.symbols ∧
      a (symVar M input T t p s) = true) ∧
      (∀ s', t ≤ T → p < Pmax input T → s' ∈ M.symbols → a (symVar M input T t p s') = true → s' = s) := by
    intro t p
    by_cases ht : t ≤ T
    · by_cases hp : p < Pmax input T
      · obtain ⟨⟨v, hv, htrue⟩, huniq⟩ := exactlyOne_unique_of_eval (symClauses_evalFormula hsym ht hp)
        rw [List.mem_map] at hv
        obtain ⟨s, hs, rfl⟩ := hv
        refine ⟨s, fun _ _ => ⟨hs, htrue⟩, ?_⟩
        intro s' _ _ hs' htrue'
        have hEq := huniq (symVar M input T t p s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
          (symVar M input T t p s') (List.mem_map.mpr ⟨s', hs', rfl⟩) htrue htrue'
        exact ((symVar_inj hp hp (Machine.symbol_lt hM hs) (Machine.symbol_lt hM hs') hEq).2.2).symm
      · exact ⟨0, fun _ hpp => absurd hpp hp, fun _ _ hpp _ _ => absurd hpp hp⟩
    · exact ⟨0, fun h _ => absurd h ht, fun _ htle _ _ _ => absurd htle ht⟩
  let symAt : Nat → Nat → Nat := fun t p => Classical.choose (hex_sym t p)
  have hsymAt : ∀ t p, (t ≤ T → p < Pmax input T → symAt t p ∈ M.symbols ∧
      a (symVar M input T t p (symAt t p)) = true) ∧
      (∀ s', t ≤ T → p < Pmax input T → s' ∈ M.symbols →
        a (symVar M input T t p s') = true → s' = symAt t p) :=
    fun t p => Classical.choose_spec (hex_sym t p)
  -- la cinta extraida en cada tiempo (longitud Pmax)
  let tapeOf : Nat → List Symbol := fun t => (List.range (Pmax input T)).map (symAt t)
  have tapeAt_tapeOf : ∀ t p, p < Pmax input T → tapeAt (tapeOf t) p = symAt t p := by
    intro t p hp
    simp [tapeOf, tapeAt, hp]
  refine ⟨fun t => (stateAt t, headAt t, tapeOf t), ?_, ?_, ?_, ?_, ?_⟩
  · -- estado inicial
    have hall := evalFormula_true_forall hinit
    have hcl : [(stateVar M 0 M.start, true)] ∈ initialClauses M input T := by
      unfold initialClauses; simp
    have htrue := hall _ hcl
    simp [evalClause, evalLit] at htrue
    exact ((hstateAt 0).2 M.start (by omega) hM.1 htrue).symm
  · -- cabezal inicial
    have hall := evalFormula_true_forall hinit
    have hcl : [(headVar M input T 0 0, true)] ∈ initialClauses M input T := by
      unfold initialClauses; simp
    have htrue := hall _ hcl
    simp [evalClause, evalLit] at htrue
    exact ((hheadAt 0).2 0 (by omega) (by simp [Pmax]) htrue).symm
  · -- cinta inicial (salvo blancos)
    intro p
    by_cases hp : p < input.length
    · have hall := evalFormula_true_forall hinit
      have hcl : [(symVar M input T 0 p (tapeAt input p), true)] ∈ initialClauses M input T := by
        unfold initialClauses
        apply List.mem_append.mpr; left
        apply List.mem_append.mpr; right
        apply List.mem_flatMap.mpr
        refine ⟨p, by rw [List.mem_range]; exact hp, ?_⟩
        rw [List.mem_singleton]
      have htrue := hall _ hcl
      simp [evalClause, evalLit] at htrue
      have huniq := (hsymAt 0 p).2 (tapeAt input p) (by omega) (by unfold Pmax; omega)
        (by rw [tapeAt_of_lt hp]; exact hinput _ (List.getElem_mem hp)) htrue
      rw [tapeAt_tapeOf 0 p (by unfold Pmax; omega), huniq]
    · by_cases hpmax : p < Pmax input T
      · have hall := evalFormula_true_forall hinit
        have hcl : [(symVar M input T 0 p 0, true)] ∈ initialClauses M input T := by
          unfold initialClauses
          apply List.mem_append.mpr; right
          rw [List.mem_map]
          refine ⟨p, ?_, rfl⟩
          rw [List.mem_range']
          exact ⟨p - input.length, by have hpp : p < input.length + T + 1 := hpmax; omega, by omega⟩
        have htrue := hall _ hcl
        simp [evalClause, evalLit] at htrue
        have huniq := (hsymAt 0 p).2 0 (by omega) hpmax hM.2.2.1 htrue
        rw [tapeAt_tapeOf 0 p hpmax, ← huniq, tapeAt_of_ge (show input.length ≤ p by omega)]
      · have h1 : tapeAt (tapeOf 0) p = 0 := by
          apply tapeAt_of_ge
          simp [tapeOf]
          have hpp : ¬ p < input.length + T + 1 := hpmax
          unfold Pmax; omega
        rw [h1, tapeAt_of_ge (show input.length ≤ p by omega)]
  · -- pasos
    · intro t ht
      have ht1 : t + 1 ≤ T := by omega
      have hq := (hstateAt t).1 (by omega)
      have hq' := (hstateAt (t + 1)).1 ht1
      have hp := (hheadAt t).1 (by omega)
      have hp' := (hheadAt (t + 1)).1 ht1
      have hs : symAt t (headAt t) ∈ M.symbols := ((hsymAt t (headAt t)).1 (by omega) hp.1).1
      have hs' : symAt (t + 1) (headAt t) ∈ M.symbols := ((hsymAt (t + 1) (headAt t)).1 ht1 hp.1).1
      -- existe una transicion legal de q,s,p a q',s',p'
      have htransB : hasTransitionB M (stateAt t) (symAt t (headAt t)) (stateAt (t + 1))
          (symAt (t + 1) (headAt t)) (headAt t) (headAt (t + 1)) = true := by
        by_cases hcase : hasTransitionB M (stateAt t) (symAt t (headAt t)) (stateAt (t + 1))
            (symAt (t + 1) (headAt t)) (headAt t) (headAt (t + 1)) = true
        · exact hcase
        · exfalso
          have hne : hasTransitionB M (stateAt t) (symAt t (headAt t)) (stateAt (t + 1))
              (symAt (t + 1) (headAt t)) (headAt t) (headAt (t + 1)) = false := by
            cases h : hasTransitionB M (stateAt t) (symAt t (headAt t)) (stateAt (t + 1))
                (symAt (t + 1) (headAt t)) (headAt t) (headAt (t + 1)) <;> simp_all
          have hall := evalFormula_true_forall htrans
          have hcl : [(stateVar M t (stateAt t), false), (headVar M input T t (headAt t), false),
              (symVar M input T t (headAt t) (symAt t (headAt t)), false),
              (stateVar M (t + 1) (stateAt (t + 1)), false),
              (symVar M input T (t + 1) (headAt t) (symAt (t + 1) (headAt t)), false),
              (headVar M input T (t + 1) (headAt (t + 1)), false)] ∈ transitionClauses M input T := by
            unfold transitionClauses
            apply List.mem_flatMap.mpr
            refine ⟨t, by rw [List.mem_range]; omega, ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨stateAt t, hq.1, ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨symAt t (headAt t), hs, ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨headAt t, by rw [List.mem_range]; exact hp.1, ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨stateAt (t + 1), hq'.1, ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨symAt (t + 1) (headAt t), hs', ?_⟩
            rw [List.mem_map]
            refine ⟨headAt (t + 1), ?_, rfl⟩
            rw [List.mem_filter]
            exact ⟨by rw [List.mem_range]; exact hp'.1, by simp [hne]⟩
          have htrue := hall _ hcl
          simp [evalClause, evalLit, (hstateAt t).1 (by omega) |>.2, (hheadAt t).1 (by omega) |>.2,
            (hsymAt t (headAt t)).1 (by omega) hp.1 |>.2, (hstateAt (t + 1)).1 ht1 |>.2,
            (hsymAt (t + 1) (headAt t)).1 ht1 hp.1 |>.2, (hheadAt (t + 1)).1 ht1 |>.2] at htrue
      obtain ⟨mv, hmvd, htr⟩ : ∃ mv, moveHead (headAt t) mv = headAt (t + 1) ∧
          (stateAt (t + 1), symAt (t + 1) (headAt t), mv) ∈ M.trans (stateAt t) (symAt t (headAt t)) := by
          unfold hasTransitionB at htransB
          rw [List.any_eq_true] at htransB
          simp only [decide_eq_true_eq] at htransB
          obtain ⟨tr, htr, hdec⟩ := htransB
          obtain ⟨e1, e2, e3⟩ := hdec
          exact ⟨tr.2.2, e3, by
            have htriple : (stateAt (t + 1), symAt (t + 1) (headAt t), tr.2.2) = tr := by
              rw [← e1, ← e2]
            rw [htriple]; exact htr⟩
      -- la cinta siguiente es updateTape de la actual
      have htape : tapeOf (t + 1) = updateTape (tapeOf t) (headAt t) (symAt (t + 1) (headAt t)) := by
        apply List.ext_getElem
        · rw [updateTape_length]
          simp [tapeOf]
          omega
        · intro r hr hr'
          have hrP : r < Pmax input T := by
            have hlen : (tapeOf (t + 1)).length = Pmax input T := by simp [tapeOf]
            rwa [hlen] at hr
          by_cases hr_eq : r = headAt t
          · have h1 : tapeAt (tapeOf (t + 1)) r = symAt (t + 1) r := tapeAt_tapeOf (t + 1) r hrP
            have h2 : tapeAt (updateTape (tapeOf t) (headAt t) (symAt (t + 1) (headAt t))) r = symAt (t + 1) (headAt t) := by
              rw [hr_eq]; exact tapeAt_updateTape_self _ _ _
            rw [← tapeAt_of_lt hr, ← tapeAt_of_lt hr', hr_eq, tapeAt_tapeOf _ _ hp.1, tapeAt_updateTape_self]
          · have hframe : evalClause a [(stateVar M t (stateAt t), false),
                (headVar M input T t (headAt t), false),
                (symVar M input T t (headAt t) (symAt t (headAt t)), false),
                (symVar M input T t r (symAt t r), false),
                (symVar M input T (t + 1) r (symAt t r), true)] = true := by
              apply evalFormula_true_forall hframe
              unfold frameClauses
              apply List.mem_flatMap.mpr
              refine ⟨t, by rw [List.mem_range]; omega, ?_⟩
              apply List.mem_flatMap.mpr
              refine ⟨stateAt t, hq.1, ?_⟩
              apply List.mem_flatMap.mpr
              refine ⟨symAt t (headAt t), hs, ?_⟩
              apply List.mem_flatMap.mpr
              refine ⟨headAt t, by rw [List.mem_range]; exact hp.1, ?_⟩
              apply List.mem_flatMap.mpr
              refine ⟨r, ?_, ?_⟩
              · rw [List.mem_filter]
                exact ⟨by rw [List.mem_range]; exact hrP, by simpa using hr_eq⟩
              · rw [List.mem_map]
                exact ⟨symAt t r, (hsymAt t r).1 (by omega) hrP |>.1, rfl⟩
            simp [evalClause, evalLit, (hstateAt t).1 (by omega) |>.2, (hheadAt t).1 (by omega) |>.2,
              (hsymAt t (headAt t)).1 (by omega) hp.1 |>.2, (hsymAt t r).1 (by omega) hrP |>.2] at hframe
            have huniq : symAt (t + 1) r = symAt t r := by
              have h1 := (hsymAt (t + 1) r).2 (symAt t r) (by omega) hrP ((hsymAt t r).1 (by omega) hrP |>.1) hframe
              exact h1.symm
            rw [← tapeAt_of_lt hr, ← tapeAt_of_lt hr', tapeAt_tapeOf _ _ hrP, huniq,
              tapeAt_updateTape_of_ne hr_eq, tapeAt_tapeOf _ _ hrP]
      exact ⟨stateAt (t + 1), symAt (t + 1) (headAt t), mv, by rw [tapeAt_tapeOf _ _ hp.1]; exact htr, rfl,
      by show headAt (t + 1) = moveHead (headAt t) mv; exact hmvd.symm, htape⟩  
  · -- aceptacion
    have hall := evalFormula_true_forall haccept
    have hcl : [(stateVar M T M.accept, true)] ∈ acceptClauses M T := by simp [acceptClauses]
    have htrue := hall _ hcl
    simp [evalClause, evalLit] at htrue
    exact (((hstateAt T).2 M.accept (by omega) hM.2.1 htrue).symm)

theorem encode_sat_iff_acceptingTrace {M : Machine} (hM : M.Valid) {input : List Symbol}
    (hinput : ∀ s ∈ input, s ∈ M.symbols) {T : Nat} :
    Satisfiable (encode M input T) ↔ AcceptingTrace M input T := by
  constructor
  · rintro ⟨a, ha⟩
    exact encode_sat_imp_acceptingTrace hM hinput ha
  · exact encode_sat_of_acceptingTrace hM hinput

/-- Un lenguaje esta en NP (en el modelo de maquinas de este
    proyecto) si lo decide una maquina no determinista con tiempo
    polinómico en la longitud de la entrada. -/
theorem np_language_iff_sat {L : List Symbol → Prop} (hL : NP_Language L) :
    ∃ (M : Machine) (Tbound : Nat → Nat), M.Valid ∧ (∃ k, ∀ n, Tbound n ≤ (n + 1) ^ k) ∧
      ∀ input, (∀ s ∈ input, s ∈ M.symbols) →
        (L input ↔ Satisfiable (encode M input (Tbound input.length))) := by
  obtain ⟨M, Tbound, hM, hk, hLacc⟩ := hL
  exact ⟨M, Tbound, hM, hk, fun input hinput =>
    (hLacc input hinput).trans (encode_sat_iff_acceptingTrace hM hinput).symm⟩

end PvsNP
