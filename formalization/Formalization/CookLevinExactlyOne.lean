-- CookLevinExactlyOne: descomposicion de exactlyOne (subobjetivo 3)
-- y puente de hasTransitionB (subobjetivo 4). La generacion por
-- maquina de exactlyOne y el filtro de transiciones requieren una
-- maquina con bucle (iterar un contador variable y un bucle
-- anidado); aqui se formaliza todo lo que no requiere bucle:
-- descomposicion, cotas por parte, codificacion de clausulas y
-- que la escritura de la codificacion ya esta cubierta por
-- writeListMachine. Los objetivos con bucle quedan aparcados con
-- su firma completa al final del archivo.

import Mathlib.Tactic.Ring

import Formalization.CookLevinAlgebra
import Formalization.CookLevinCounters
import Formalization.CookLevinLiteralBound

namespace PvsNP

/-- Parte "al menos uno" de exactlyOne: una sola clausula con los
    literales positivos de todas las variables. -/
def exactlyOneAtLeastOne (vars : List Nat) : List (List Lit) :=
  [vars.map (fun v => (v, true))]

/-- Parte "a lo sumo uno" de exactlyOne: una clausula negativa por
    par ordenado por valor (v1, v2) con v2 > v1. -/
def exactlyOneAtMostOne (vars : List Nat) : List (List Lit) :=
  vars.flatMap (fun v₁ => (vars.filter (fun v₂ => v₂ > v₁)).map
    (fun v₂ => [(v₁, false), (v₂, false)]))

theorem exactlyOne_eq_append (vars : List Nat) :
    exactlyOne vars = exactlyOneAtLeastOne vars ++ exactlyOneAtMostOne vars := rfl

theorem exactlyOneAtLeastOne_totalLiterals_eq {vars : List Nat} :
    totalLiterals (exactlyOneAtLeastOne vars) = vars.length := by
  simp [exactlyOneAtLeastOne, totalLiterals]

theorem exactlyOneAtMostOne_totalLiterals_le {vars : List Nat} :
    totalLiterals (exactlyOneAtMostOne vars) ≤ 2 * (vars.length * vars.length) := by
  have hinner : ∀ v₁ : Nat,
      totalLiterals ((vars.filter (fun v₂ => v₂ > v₁)).map
        (fun v₂ => [(v₁, false), (v₂, false)])) ≤ 2 * vars.length := by
    intro v₁
    have hcl : ∀ cl ∈ (vars.filter (fun v₂ => v₂ > v₁)).map
        (fun v₂ => [(v₁, false), (v₂, false)]), cl.length ≤ 2 := by
      intro cl hcl
      rw [List.mem_map] at hcl
      obtain ⟨v₂, _hv₂, rfl⟩ := hcl
      rfl
    have hcl' : ∀ x ∈ ((vars.filter (fun v₂ => v₂ > v₁)).map
        (fun v₂ => [(v₁, false), (v₂, false)])).map List.length, x ≤ 2 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨cl, hcl_mem, rfl⟩ := hx
      exact hcl cl hcl_mem
    calc totalLiterals ((vars.filter (fun v₂ => v₂ > v₁)).map
          (fun v₂ => [(v₁, false), (v₂, false)]))
        = List.sum (((vars.filter (fun v₂ => v₂ > v₁)).map
            (fun v₂ => [(v₁, false), (v₂, false)])).map List.length) := rfl
      _ ≤ (((vars.filter (fun v₂ => v₂ > v₁)).map
            (fun v₂ => [(v₁, false), (v₂, false)])).map List.length).length * 2 :=
          sum_le_mul_length hcl'
      _ = (vars.filter (fun v₂ => v₂ > v₁)).length * 2 := by
          rw [List.length_map, List.length_map]
      _ ≤ vars.length * 2 :=
          Nat.mul_le_mul (List.length_filter_le _ _) (Nat.le_refl _)
      _ = 2 * vars.length := Nat.mul_comm _ _
  unfold exactlyOneAtMostOne
  rw [totalLiterals_flatMap]
  calc List.sum (vars.map (fun v₁ => totalLiterals
            ((vars.filter (fun v₂ => v₂ > v₁)).map
              (fun v₂ => [(v₁, false), (v₂, false)]))))
      ≤ (vars.map (fun v₁ => totalLiterals
            ((vars.filter (fun v₂ => v₂ > v₁)).map
              (fun v₂ => [(v₁, false), (v₂, false)])))).length * (2 * vars.length) := by
        refine sum_le_mul_length (fun x hx => ?_)
        rw [List.mem_map] at hx
        obtain ⟨v₁, _hv₁, rfl⟩ := hx
        exact hinner v₁
    _ = vars.length * (2 * vars.length) := by rw [List.length_map]
    _ = 2 * (vars.length * vars.length) := by ac_rfl

/-- Codificacion en simbolos de una lista de clausulas: cada
    literal se serializa con litSym y las clausulas se separan con
    un 0. Es exactamente el cuerpo de encodeSym. -/
def encodeClausesSym (φ : List (List Lit)) : List Symbol :=
  φ.flatMap (fun clause => clause.map litSym ++ [0])

theorem encodeSym_eq_encodeClausesSym {M : Machine} {input : List Symbol} {T : Nat} :
    encodeSym M input T = encodeClausesSym (encode M input T) := rfl

theorem encodeClausesSym_length {φ : List (List Lit)} :
    (encodeClausesSym φ).length = totalLiterals φ + φ.length := by
  have hgen : ∀ ψ : List (List Lit),
      List.sum ((ψ.map (fun cl => cl.length + 1))) =
        List.sum (ψ.map List.length) + ψ.length := by
    intro ψ
    induction ψ with
    | nil => rfl
    | cons cl rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        List.length_cons]
      omega
  rw [encodeClausesSym, List.length_flatMap]
  simp only [List.length_append, List.length_map, List.length_singleton]
  exact hgen φ

theorem encodeClausesSym_mem {φ : List (List Lit)} {s : Symbol}
    (hs : s ∈ encodeClausesSym φ) :
    (∃ lit ∈ φ.flatMap id, litSym lit = s) ∨ s = 0 := by
  unfold encodeClausesSym at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨cl, _hcl, hs⟩ := hs
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  · rw [List.mem_map] at hs
    obtain ⟨lit, hlit, rfl⟩ := hs
    refine Or.inl ⟨lit, ?_, rfl⟩
    rw [List.mem_flatMap]
    exact ⟨cl, _hcl, hlit⟩
  · simp at hs
    exact Or.inr hs

/-- Si un literal aparece en exactlyOne vars, su variable aparece
    en vars (en ambas partes de la descomposicion). -/
theorem mem_exactlyOne_vars {vars : List Nat} {lit : Lit}
    (h : lit ∈ (exactlyOne vars).flatMap id) : lit.1 ∈ vars := by
  rw [List.mem_flatMap] at h
  obtain ⟨cl, hcl, hlit⟩ := h
  simp only [id_eq] at hlit
  rw [exactlyOne_eq_append, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · rw [exactlyOneAtLeastOne, List.mem_singleton] at hcl
    rw [hcl] at hlit
    rw [List.mem_map] at hlit
    obtain ⟨v, hv, hlit⟩ := hlit
    obtain rfl : lit = (v, true) := hlit.symm
    exact hv
  · rw [exactlyOneAtMostOne, List.mem_flatMap] at hcl
    obtain ⟨v₁, _hv₁, hcl⟩ := hcl
    rw [List.mem_map] at hcl
    obtain ⟨v₂, hv₂, hcl'⟩ := hcl
    rw [List.mem_filter] at hv₂
    rw [← hcl'] at hlit
    rw [List.mem_cons] at hlit
    rcases hlit with rfl | hlit
    · exact _hv₁
    · rw [List.mem_singleton] at hlit
      obtain rfl : lit = (v₂, false) := hlit
      exact hv₂.1

/-- Cota superior para las variables de vars, para acotar los
    simbolos de la codificacion. -/
theorem List.le_foldr_max {l : List Nat} {a : Nat} (h : a ∈ l) :
    a ≤ List.foldr Nat.max 0 l := by
  induction l with
  | nil => simp at h
  | cons b rest ih =>
    rw [List.mem_cons] at h
    rw [List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Escribir la codificacion de exactlyOne vars esta cubierto por
    writeListMachine: basta acotar los simbolos de litSym por
    2 * (maximo de vars) + 3. La generacion de la lista (enumerar
    vars y sus pares) es la parte aparcada; la escritura no. -/
theorem exactlyOneSym_writeable (vars : List Nat) :
    ComputesInSteps (fun _ => True)
      (writeListMachine (encodeClausesSym (exactlyOne vars))
        (2 * List.foldr Nat.max 0 vars + 3))
      (fun h0 input => updateTape (List.take h0 input ++
        encodeClausesSym (exactlyOne vars) ++
        List.drop (h0 + (encodeClausesSym (exactlyOne vars)).length) input)
        (h0 + (encodeClausesSym (exactlyOne vars)).length)
        (tapeAt (List.take h0 input ++ encodeClausesSym (exactlyOne vars) ++
          List.drop (h0 + (encodeClausesSym (exactlyOne vars)).length) input)
          (h0 + (encodeClausesSym (exactlyOne vars)).length)))
      (fun h0 _ => h0 + (encodeClausesSym (exactlyOne vars)).length)
      (fun h0 len => if h0 + (encodeClausesSym (exactlyOne vars)).length < len then len
        else h0 + (encodeClausesSym (exactlyOne vars)).length + 1)
      (fun _ _ => (encodeClausesSym (exactlyOne vars)).length + 1) := by
  apply writeListMachine_computesInSteps
  · intro s hs
    rcases encodeClausesSym_mem hs with ⟨lit, hlit, rfl⟩ | rfl
    · have hv : lit.1 ∈ vars := mem_exactlyOne_vars hlit
      rcases lit with ⟨v, b⟩
      have hv' : v ∈ vars := hv
      have hmax := List.le_foldr_max hv'
      cases b with
      | true =>
        show 2 * v + 1 + 1 < 2 * List.foldr Nat.max 0 vars + 3
        omega
      | false =>
        show 2 * v + 0 + 1 < 2 * List.foldr Nat.max 0 vars + 3
        omega
    · exact Nat.zero_lt_succ _
  · exact Nat.le_add_left 1 _

/-- Puente booleano para el filtro de transiciones: hasTransitionB
    vale si y solo si alguna entrada de M.trans q s coincide con
    (q', s', p -> p'). -/
theorem hasTransitionB_iff_exists {M : Machine} {q s q' s' p p' : Nat} :
    hasTransitionB M q s q' s' p p' = true ↔
      ∃ tr ∈ M.trans q s, tr.1 = q' ∧ tr.2.1 = s' ∧ moveHead p tr.2.2 = p' := by
  unfold hasTransitionB
  rw [List.any_eq_true]
  constructor
  · intro h
    obtain ⟨tr, htr, hdec⟩ := h
    refine ⟨tr, htr, ?_⟩
    exact decide_eq_true_eq.mp hdec
  · rintro ⟨tr, htr, hcond⟩
    exact ⟨tr, htr, decide_eq_true_eq.mpr hcond⟩

/-- APARCADO (subobjetivo 3): generacion de exactlyOne por maquina.
    Desde la cinta en blanco (input = []) y con cabezal 0, una
    maquina valida y determinista escribe la codificacion de
    exactlyOne (M.states.map (stateVar M t)) en tiempo polinomico.
    Falta: maquina con bucle (enumerar t, q y los pares v1 < v2
    con contadores unarios y multiplicacion por contador variable).
    La escritura de la lista ya esta cubierta por
    exactlyOneSym_writeable; lo que falta es computarla. -/
def ExactlyOneMachineGoal : Prop :=
  ∀ (M : Machine) (T t : Nat), ∃ (Menc : Machine) (lb tcost : Nat → Nat),
    Menc.Valid ∧ Deterministic Menc ∧
    ComputesInSteps0 (fun input => input = []) Menc
      (fun _ => encodeClausesSym (exactlyOne (M.states.map (stateVar M t))))
      (fun _ => 0) lb tcost ∧ PolyTimeBoundC tcost

/-- APARCADO (subobjetivo 4): filtro de transiciones por maquina.
    Una maquina valida y determinista, dada una lista de entradas
    codificadas [q', s', moveCode mv, 0] en la cinta, acepta si y
    solo si alguna entrada coincide con (q', s') llevando el
    cabezal de p a p' (es decir, hasTransitionB M q s q' s' p p').
    Falta: barrer la lista de entradas con un bucle y decidir
    cada una (checkTransition_decides decide una sola entrada). -/
def HasTransitionFilterGoal : Prop :=
  ∀ (M : Machine) (q s q' s' p p' : Nat),
    ∃ (Menc : Machine) (tcost : Nat → Nat → Nat),
      Menc.Valid ∧ Deterministic Menc ∧
      ∀ (entries : List (Nat × Nat × Move)),
        AcceptingTrace Menc
          (entries.flatMap (fun tr => [tr.1, tr.2.1, moveCode tr.2.2, 0]))
          (tcost entries.length entries.length) ↔
        hasTransitionB M q s q' s' p p' = true

end PvsNP
