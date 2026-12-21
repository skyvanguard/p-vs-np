-- CliqueEfficiency: representación finita explícita del grafo de la
-- reducción 3-SAT -> CLIQUE (Karp, 1972). Complementa, sin tocar,
-- `sat_iff_clique` (que trabaja con la predicado `Adjacent` y una
-- función total `f : Nat -> Nat`).
--
-- La reducción de `notes/10` paso 3 no estaba cerrada para CLIQUE:
-- no había un conjunto de vértices ni una lista de aristas finitos
-- con cota de tamaño. Aquí se fijan: vértices = 3 por cláusula,
-- adyacencia decidible por inspección de `litAt` (sin `Classical`)
-- y una lista de aristas cuya longitud es ≤ (3·m)² para `m`
-- cláusulas. La corrección de la reducción (equivalencia
-- satisfacible ↔ clique) ya está demostrada en `SolutionClique`;
-- esto solo certifica la finitud / tamaño de la representación.

import Formalization.ThreeSatCliqueDefs

namespace PvsNP

-- Auxiliar local (nombre propio para no chocar con los lemas de
-- `SolutionCookLevin`, que este archivo no importa).
theorem length_flatMap_le' {α β : Type} {l : List α} {f : α → List β} {k : Nat}
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (f x).length ≤ k := h x (by simp)
      have h2 : (xs.flatMap f).length ≤ xs.length * k := ih (fun y hy => h y (by simp [hy]))
      calc (f x).length + (xs.flatMap f).length ≤ k + xs.length * k := Nat.add_le_add h1 h2
        _ = (xs.length + 1) * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]



/-- Vértices de un grafo con `n` cláusulas: `(i, p)` con `i < n` y
    `p < 3`. -/
def verticesOf (n : Nat) : List Vertex :=
  (List.range n).flatMap (fun i => (List.range 3).map (fun p => (i, p)))

theorem verticesOf_length (n : Nat) : (verticesOf n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h : List.range (n + 1) = List.range n ++ [n] := List.range_succ
      unfold verticesOf
      rw [h, List.flatMap_append, List.length_append]
      have ih' : ((List.range n).flatMap (fun i => (List.range 3).map (fun p => (i, p)))).length
          = 3 * n := ih
      rw [ih']
      simp only [List.length_flatMap, List.length_map, List.length_range, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

/-- El conjunto finito de vértices del grafo asociado a `φ`. -/
def vertices (φ : List (List Lit)) : List Vertex := verticesOf φ.length

theorem vertices_length (φ : List (List Lit)) :
    (vertices φ).length = 3 * φ.length := verticesOf_length φ.length

theorem mem_vertices {φ : List (List Lit)} {v : Vertex} :
    v ∈ vertices φ ↔ v.1 < φ.length ∧ v.2 < 3 := by
  unfold vertices verticesOf
  constructor
  · intro h
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, h_eq⟩ := List.mem_map.mp hmem
    have h1 : i = v.1 := congrArg Prod.fst h_eq
    have h2 : p = v.2 := congrArg Prod.snd h_eq
    rw [← h1, ← h2]
    exact ⟨List.mem_range.mp hi, List.mem_range.mp hp⟩
  · rintro ⟨h1, h2⟩
    exact List.mem_flatMap.mpr ⟨v.1, List.mem_range.mpr h1,
      List.mem_map.mpr ⟨v.2, List.mem_range.mpr h2,
        by cases v with | mk a b => rfl⟩⟩

/-- Complementariedad como booleano computable. -/
def complementaryB (l₁ l₂ : Lit) : Bool :=
  decide (l₁.1 = l₂.1) && decide (l₁.2 ≠ l₂.2)

theorem complementary_iff_complementaryB {l₁ l₂ : Lit} :
    complementary l₁ l₂ ↔ complementaryB l₁ l₂ = true := by
  unfold complementary complementaryB
  simp [Bool.and_eq_true]

/-- Adyacencia como booleano computable: si alguno de los vértices no
    existe (`litAt = none`), la condición universal de `Adjacent`
    es vacía y la arista no se descarta por ese motivo. -/
def adjacentB (φ : List (List Lit)) (u v : Vertex) : Bool :=
  decide (u ≠ v) && decide (u.1 ≠ v.1) &&
    match litAt φ u, litAt φ v with
    | some l₁, some l₂ => !complementaryB l₁ l₂
    | _, _ => true

theorem Adjacent_iff_adjacentB {φ : List (List Lit)} {u v : Vertex} :
    Adjacent φ u v ↔ adjacentB φ u v = true := by
  unfold Adjacent adjacentB
  cases hu : litAt φ u <;> cases hv : litAt φ v <;>
    simp [hu, hv, complementary_iff_complementaryB, Bool.and_eq_true]
  -- Only the `(some, some)` case survives simp, as an associativity of ∧.
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Lista finita de aristas: todos los pares de vértices adyacentes. -/
def edges (φ : List (List Lit)) : List (Vertex × Vertex) :=
  ((vertices φ).flatMap (fun u => (vertices φ).map (fun v => (u, v)))).filter
    (fun uv => adjacentB φ uv.1 uv.2)

theorem edges_length_le (φ : List (List Lit)) :
    (edges φ).length ≤ (3 * φ.length) * (3 * φ.length) := by
  unfold edges
  calc (((vertices φ).flatMap (fun u => (vertices φ).map (fun v => (u, v)))).filter
        (fun uv => adjacentB φ uv.1 uv.2)).length
      ≤ ((vertices φ).flatMap (fun u => (vertices φ).map (fun v => (u, v)))).length :=
        List.length_filter_le _ _
    _ ≤ (vertices φ).length * (vertices φ).length :=
        length_flatMap_le' (fun _ _ => by simp [List.length_map])
    _ = (3 * φ.length) * (3 * φ.length) := by rw [vertices_length]

end PvsNP
