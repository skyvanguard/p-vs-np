-- Cook-Levin: SAT es NP-completo. Formalizacion del nucleo
-- (notes/03 §2). Sin Mathlib: modelo de maquina abstracto con
-- cinta finita (las celdas fuera de la lista son el blanco 0),
-- cabezal en Nat con clamp a la izquierda, y transiciones
-- no deterministas como listas. La traza es una funcion
-- t ↦ configuracion. Esta ronda: definiciones, codificacion y
-- completitud (traza aceptante -> formula satisfacible).
-- Sonoridad (asignacion satisfactoria -> traza aceptante) en
-- la siguiente ronda.

import Formalization.SolutionSat3Sat

attribute [instance 100] Classical.propDecidable

namespace PvsNP

abbrev Symbol := Nat

/-- Movimiento del cabezal. -/
inductive Move where
  | Left | Right | Stay
  deriving DecidableEq, Repr

/-- Maquina de Turing abstracta (no determinista). -/
structure Machine where
  states : List Nat
  symbols : List Nat
  start : Nat
  accept : Nat
  trans : Nat → Symbol → List (Nat × Symbol × Move)

/-- Validez: estados y simbolos son exactamente {0, ..., L-1}
    (la numeracion de variables usa el valor como indice),
    inicio/aceptacion dentro de ellos, blanco 0 presente, y
    transiciones dentro de las listas declaradas. -/
def Machine.Valid (M : Machine) : Prop :=
  M.start ∈ M.states ∧ M.accept ∈ M.states ∧ 0 ∈ M.symbols ∧
  M.states = List.range M.states.length ∧
  M.symbols = List.range M.symbols.length ∧
  ∀ q s, q ∈ M.states → s ∈ M.symbols →
    ∀ tr ∈ M.trans q s, tr.1 ∈ M.states ∧ tr.2.1 ∈ M.symbols

abbrev Config := Nat × Nat × List Symbol

/-- Simbolo en la posicion p de la cinta (blanco fuera de la lista). -/
def tapeAt (tape : List Symbol) (p : Nat) : Symbol := tape.getD p 0

/-- Actualizacion de la cinta en la posicion p. -/
def updateTape : List Symbol → Nat → Symbol → List Symbol
  | [], 0, s => [s]
  | [], p + 1, s => 0 :: updateTape [] p s
  | _ :: xs, 0, s => s :: xs
  | x :: xs, p + 1, s => x :: updateTape xs p s

def moveHead (p : Nat) (mv : Move) : Nat := match mv with
  | .Left => p - 1
  | .Right => p + 1
  | .Stay => p

/-- Un paso de la maquina. -/
def Step (M : Machine) (cfg cfg' : Config) : Prop :=
  ∃ q' s' mv, (q', s', mv) ∈ M.trans cfg.1 (tapeAt cfg.2.2 cfg.2.1) ∧
    cfg'.1 = q' ∧ cfg'.2.1 = moveHead cfg.2.1 mv ∧
    cfg'.2.2 = updateTape cfg.2.2 cfg.2.1 s'

/-- Traza aceptante: la cinta inicial coincide con la entrada
    salvo blancos finales (tapeAt igual en todas las posiciones). -/
def AcceptingTrace (M : Machine) (input : List Symbol) (T : Nat) : Prop :=
  ∃ trace : Nat → Config, (trace 0).1 = M.start ∧ (trace 0).2.1 = 0 ∧
    (∀ p, tapeAt (trace 0).2.2 p = tapeAt input p) ∧
    (∀ t, t < T → Step M (trace t) (trace (t + 1))) ∧ (trace T).1 = M.accept

/-- Numero maximo de posiciones alcanzables en T pasos. -/
def Pmax (input : List Symbol) (T : Nat) : Nat := input.length + T + 1

/-- Variables de la codificacion: estado, cabezal y simbolo.
    Las tres familias son disjuntas por aritmetica de offsets. -/
def stateVar (M : Machine) (t q : Nat) : Nat := t * M.states.length + q

def headVar (M : Machine) (input : List Symbol) (T t p : Nat) : Nat :=
  (T + 1) * M.states.length + t * Pmax input T + p

def symVar (M : Machine) (input : List Symbol) (T t p s : Nat) : Nat :=
  (T + 1) * M.states.length + (T + 1) * Pmax input T +
    (t * Pmax input T + p) * M.symbols.length + s

def exactlyOne (vars : List Nat) : List (List Lit) :=
  [vars.map (fun v => (v, true))] ++
    vars.flatMap (fun v₁ => (vars.filter (fun v₂ => v₂ > v₁)).map (fun v₂ => [(v₁, false), (v₂, false)]))

/-- Familia 1: exactamente un estado por tiempo. -/
def stateClauses (M : Machine) (T : Nat) : List (List Lit) :=
  (List.range (T + 1)).flatMap (fun t => exactlyOne (M.states.map (stateVar M t)))

/-- Familia 2: exactamente una posicion del cabezal por tiempo. -/
def headClauses (M : Machine) (input : List Symbol) (T : Nat) : List (List Lit) :=
  (List.range (T + 1)).flatMap (fun t =>
    exactlyOne ((List.range (Pmax input T)).map (headVar M input T t)))

/-- Familia 3: exactamente un simbolo por celda. -/
def symClauses (M : Machine) (input : List Symbol) (T : Nat) : List (List Lit) :=
  (List.range (T + 1)).flatMap (fun t =>
    (List.range (Pmax input T)).flatMap (fun p =>
      exactlyOne (M.symbols.map (symVar M input T t p))))

/-- Familia 4: fila inicial (estado inicial, cabezal en 0, cinta = entrada). -/
def initialClauses (M : Machine) (input : List Symbol) (T : Nat) : List (List Lit) :=
  [[(stateVar M 0 M.start, true)], [(headVar M input T 0 0, true)]] ++
    (List.range input.length).flatMap (fun p => [[(symVar M input T 0 p (tapeAt input p), true)]]) ++
    (List.range' input.length (T + 1)).map (fun p => [(symVar M input T 0 p 0, true)])

/-- Familia 5: estado de aceptacion en el tiempo T. -/
def acceptClauses (M : Machine) (T : Nat) : List (List Lit) :=
  [[(stateVar M T M.accept, true)]]

/-- ¿Existe una transicion (q,s) -> (q',s') que lleve el cabezal
    de p a p'? (Booleano, para filtrar las clausulas prohibidas.) -/
def hasTransitionB (M : Machine) (q s q' s' p p' : Nat) : Bool :=
  (M.trans q s).any (fun tr =>
    decide (tr.1 = q' ∧ tr.2.1 = s' ∧ moveHead p tr.2.2 = p'))

/-- Familia 6: prohibir combinaciones ilegales (q,s,p) -> (q',s',p').
    Si el estado q, el cabezal p y el simbolo s valen en t, y el
    estado q', el simbolo s' en p y el cabezal p' valen en t+1,
    entonces debe existir una transicion que lo produzca. -/
def transitionClauses (M : Machine) (input : List Symbol) (T : Nat) : List (List Lit) :=
  (List.range T).flatMap (fun t =>
    M.states.flatMap (fun q =>
      M.symbols.flatMap (fun s =>
        (List.range (Pmax input T)).flatMap (fun p =>
          M.states.flatMap (fun q' =>
            M.symbols.flatMap (fun s' =>
              ((List.range (Pmax input T)).filter
                (fun p' => !hasTransitionB M q s q' s' p p')).map
                (fun p' => [(stateVar M t q, false), (headVar M input T t p, false),
                  (symVar M input T t p s, false), (stateVar M (t + 1) q', false),
                  (symVar M input T (t + 1) p s', false),
                  (headVar M input T (t + 1) p', false)])))))))

/-- Familia 7: marco. Si el cabezal esta en p en t, el simbolo de
    cualquier otra celda p' no cambia de t a t+1. -/
def frameClauses (M : Machine) (input : List Symbol) (T : Nat) : List (List Lit) :=
  (List.range T).flatMap (fun t =>
    M.states.flatMap (fun q =>
      M.symbols.flatMap (fun s =>
        (List.range (Pmax input T)).flatMap (fun p =>
          ((List.range (Pmax input T)).filter (fun p' => p' ≠ p)).flatMap (fun p' =>
            M.symbols.map (fun s' =>
              [(stateVar M t q, false), (headVar M input T t p, false),
               (symVar M input T t p s, false), (symVar M input T t p' s', false),
               (symVar M input T (t + 1) p' s', true)]))))))

/-- Familia 8: continuidad del cabezal (salto de a lo sumo 1). -/
def headContinuityClauses (M : Machine) (input : List Symbol) (T : Nat) :
    List (List Lit) :=
  (List.range T).flatMap (fun t =>
    (List.range (Pmax input T)).flatMap (fun p =>
      ((List.range (Pmax input T)).filter (fun p' => p' < p - 1 ∨ p < p' - 1)).map
        (fun p' => [(headVar M input T t p, false), (headVar M input T (t + 1) p', false)])))

/-- La codificacion completa del tableau. -/
def encode (M : Machine) (input : List Symbol) (T : Nat) : List (List Lit) :=
  stateClauses M T ++ headClauses M input T ++ symClauses M input T ++
    initialClauses M input T ++ acceptClauses M T ++
    transitionClauses M input T ++ frameClauses M input T ++
    headContinuityClauses M input T


/-- Asignación construida desde una traza: una variable es true si
    corresponde al estado/cabezal/simbolo de la traza en su tiempo. -/
noncomputable def traceAssignment (M : Machine) (input : List Symbol) (T : Nat)
    (trace : Nat → Config) (v : Nat) : Bool :=
  if h : (∃ t q, t ≤ T ∧ q ∈ M.states ∧ v = stateVar M t q ∧ q = (trace t).1) ∨
         (∃ t p, t ≤ T ∧ p < Pmax input T ∧ v = headVar M input T t p ∧ p = (trace t).2.1) ∨
         (∃ t p s, t ≤ T ∧ p < Pmax input T ∧ s ∈ M.symbols ∧
           v = symVar M input T t p s ∧ s = tapeAt (trace t).2.2 p) then true else false

end PvsNP
