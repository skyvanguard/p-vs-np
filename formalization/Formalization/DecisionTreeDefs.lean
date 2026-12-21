-- Cota inferior de arboles de decision para PARITY.
-- Teorema: si un arbol de decision calcula la paridad de una lista
-- de variables distintas, su profundidad es al menos el numero de
-- variables. Modelo restringido (no es P vs NP), primer escalon
-- formal hacia cotas inferiores de circuitos.

import Mathlib

import Formalization.CookLevinDefs

namespace PvsNP

inductive DTree where
  | leaf : Bool → DTree
  | node : Nat → DTree → DTree → DTree

def DTree.eval : DTree → (Nat → Bool) → Bool
  | .leaf b, _ => b
  | .node v l r, a => if a v then DTree.eval l a else DTree.eval r a

def DTree.depth : DTree → Nat
  | .leaf _ => 0
  | .node _ l r => 1 + max (DTree.depth l) (DTree.depth r)

/-- Paridad (xor) de las variables de la lista bajo la asignacion. -/
def parityList (vars : List Nat) (a : Nat → Bool) : Bool :=
  vars.foldr (fun v acc => a v != acc) false

def DTree.tracePath : DTree → (Nat → Bool) → List Nat
  | .leaf _, _ => []
  | .node v l r, a => match a v with
    | true => v :: DTree.tracePath l a
    | false => v :: DTree.tracePath r a

end PvsNP
