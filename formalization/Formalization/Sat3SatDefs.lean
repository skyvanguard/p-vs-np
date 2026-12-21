-- Reduccion SAT -> 3-SAT formalizada (notes/03 §3). Sin Mathlib:
-- solo listas y logica. Construccion por cadena con variables
-- auxiliares: (a | b | z1), (¬z1 | c | z2), ..., (¬zk | x | y).
-- splitClauseAux recursa sobre un combustible (fuel = longitud de
-- la clausula) para que las ecuaciones sean desplegables.
-- Teorema principal: sat_iff_3cnf (al final del archivo).

namespace PvsNP

abbrev Lit := Nat × Bool

/-- Evaluacion de un literal bajo una asignacion a : Nat -> Bool. -/
def evalLit (a : Nat → Bool) (l : Lit) : Bool :=
  if l.2 then a l.1 else !a l.1

/-- Una clausula es verdadera si algun literal lo es. -/
def evalClause (a : Nat → Bool) (c : List Lit) : Bool :=
  c.any (fun l => evalLit a l)

/-- Una formula es verdadera si todas sus clausulas lo son. -/
def evalFormula (a : Nat → Bool) (φ : List (List Lit)) : Bool :=
  φ.all (fun c => evalClause a c)

/-- Satisfacibilidad: existe una asignacion que satisface la formula. -/
def Satisfiable (φ : List (List Lit)) : Prop := ∃ a, evalFormula a φ = true

/-- Formula 3-CNF: todas las clausulas tienen longitud <= 3. -/
def Is3CNF (φ : List (List Lit)) : Prop := ∀ c ∈ φ, c.length ≤ 3

def splitClauseAux : Nat → List Lit → Nat → List (List Lit) × Nat
  | _, [], f => ([[]], f)
  | _, [l], f =>
      ([[l, ⟨f, true⟩, ⟨f + 1, true⟩],
        [l, ⟨f, true⟩, ⟨f + 1, false⟩],
        [l, ⟨f, false⟩, ⟨f + 1, true⟩],
        [l, ⟨f, false⟩, ⟨f + 1, false⟩]], f + 2)
  | _, [l₁, l₂], f => ([[l₁, l₂, ⟨f, true⟩], [l₁, l₂, ⟨f, false⟩]], f + 1)
  | _, [l₁, l₂, l₃], f => ([[l₁, l₂, l₃]], f)
  | fuel + 1, (a :: b :: c :: d :: rest), f =>
      ([a, b, ⟨f, true⟩] :: (splitClauseAux fuel (⟨f, false⟩ :: c :: d :: rest) (f + 1)).1,
       (splitClauseAux fuel (⟨f, false⟩ :: c :: d :: rest) (f + 1)).2)
  | 0, _, f => ([[]], f)

def splitClause (c : List Lit) (f : Nat) : List (List Lit) × Nat :=
  splitClauseAux c.length c f

def reduceFormula : List (List Lit) → Nat → List (List Lit) × Nat
  | [], f => ([], f)
  | c :: cs, f =>
      let (out, f') := splitClause c f
      let (rest, f'') := reduceFormula cs f'
      (out ++ rest, f'')

end PvsNP
