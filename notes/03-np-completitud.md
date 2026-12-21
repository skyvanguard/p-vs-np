# 03 — NP-completitud y el teorema de Cook–Levin

> Estado: **borrador fundacional**. El bosquejo de Cook–Levin de §2 es
> la idea correcta en el nivel de esqueleto; la construcción completa
> (cláusulas locales, contadores, codificación del alfabeto) se
> completará al releer Cook (1971) en la Fase 1.

## 1. Definiciones

- `L` es **NP-duro** (NP-hard) si todo `A ∈ NP` se reduce a `L` por
  reducción polinómica many-one. `[TEOREMA / definición]`
- `L` es **NP-completo** si `L ∈ NP` y `L` es NP-duro. `[TEOREMA /
  definición]`

Corolario `[TEOREMA]`: si un problema NP-completo está en P, entonces
todo `A ∈ NP` está en P (componer reducción + algoritmo), es decir
`P = NP`. Por tanto, basta un NP-completo para decidir el problema.

## 2. Teorema de Cook–Levin

`[TEOREMA]` **SAT** (¿es satisfacible una fórmula proposicional en
forma normal conjuntiva?) es NP-completo.

- `SAT ∈ NP`: el certificado es una asignación de verdad; verificarla
  es lineal en el tamaño de la fórmula.
- **Dureza:** para todo `A ∈ NP`, se reduce `A` a SAT. Esbozo de la
  construcción (Cook 1971; Levin, independientemente, 1965–66):
  1. Sea `M` una máquina no determinista de tiempo `p(n)` que decide
     `A`. Suponer sin pérdida que `M` se detiene en exactamente
     `p(n)` pasos (reloj).
  2. Variables de la fórmula: `x_{t,q,i}` = "en el paso `t`, el cabezal
     está en el estado `q` y el símbolo de la casilla `i` es el dado".
     El tableau de configuraciones tiene tamaño polinómico
     (`p(n) × p(n)` celdas).
  3. Cláusulas locales que fuerzan: (a) exactamente un estado y una
     posición de cabezal por paso; (b) la primera fila codifica la
     entrada `x`; (c) cada paso obedece a la tabla de transición de
     `M` (incluidas las ramas no deterministas); (d) alguna fila final
     está en estado de aceptación.
  4. La fórmula es satisfacible **si y solo si** existe una rama
     aceptante de `M` sobre `x`, es decir, si y solo si `x ∈ A`.
  La construcción es polinómica porque el tableau tiene tamaño
  polinómico y las cláusulas son locales (de tamaño constante).

  **Completitud formalizada y verificada por nanoda en la ronda 4:**
  `encode_sat_of_acceptingTrace` en
  `formalization/Formalization/SolutionCookLevin.lean` — toda traza
  aceptante de una máquina abstracta (cinta finita, movimientos con
  clamp en 0, transiciones no deterministas) hace satisfactoria la
  codificación SAT del tableau (8 familias de cláusulas: exactamente-uno,
  inicial, aceptación, prohibición de transiciones ilegales por posición
  siguiente, marco y continuidad del cabezal). La dirección contraria
  (sonoridad: asignación ⇒ traza) queda para la siguiente ronda.

  **Sonoridad formalizada y verificada por nanoda en la ronda 5:**
  `encode_sat_iff_acceptingTrace` en
  `formalization/Formalization/SolutionCookLevinSound.lean` (extracción
  de estado/cabezal/cinta por unicidad de las familias exactamente-uno,
  paso `Step` vía cláusulas de transición/marco/continuidad), y el
  corolario `np_language_iff_sat`: todo lenguaje NP (máquina no
  determinista con tiempo polinómico en nuestra definición) se reduce
  a SAT. Con SAT → 3-SAT y 3-SAT → CLIQUE ya verificados, la cadena
  `NP ⊆ SAT` está completa en este modelo.

La consecuencia práctica es enorme: **SAT es el problema NP-completo
canónico**. Todos los demás se obtienen reduciéndolos desde SAT (o
desde otro NP-completo ya conocido).

## 3. Reducciones ejemplares

Todas `[TEOREMA]` (Karp 1972 y posteriores; se verificarán una a una
en la Fase 1).

- **SAT → 3-SAT** (cláusulas de longitud ≤ 3): sustitución de una
  cláusula larga por una cadena de cláusulas ternarias con variables
  auxiliares; preserva satisfacibilidad. **Formalizado en Lean y
  verificado por segundo kernel (nanoda) en la ronda 1 del objetivo
  autónomo:** `formalization/Formalization/SolutionSat3Sat.lean`
  (teorema `sat_iff_3cnf`, axiomas solo `propext, Classical.choice,
  Quot.sound`; `comparator-sat3sat.json`: PASS). Construcción por
  cadena con combustible, sin Mathlib.
- **3-SAT → CLIQUE** (¿hay un clique de tamaño ≥ `k`?): grafo con un
  vértice por literal; arista entre vértices de cláusulas distintas y
  literales no contradictorios; un clique de tamaño `m` (número de
  cláusulas) corresponde exactamente a una asignación satisfactoria.
  **Formalizado y verificado por nanoda en la ronda 2:** teorema
  `sat_iff_clique` en `formalization/Formalization/SolutionClique.lean`
  (clique por función `f`, asignación elegida clásica; axiomas solo
  `propext, Classical.choice, Quot.sound`; `comparator-clique.json`
  PASS).
- **3-SAT → INDEPENDENT SET** (complemento del grafo anterior).
- **3-SAT → VERTEX COVER, COLORING, HAMILTONIAN PATH, SUBSET SUM,
  KNAPSACK, TRAVELING SALESPERSON (decisión), 3-DIMENSIONAL MATCHING**,
  etc. (lista de Karp: 21 problemas; extensiones posteriores: cientos).
- La dirección importa: "3-SAT se reduce a CLIQUE" ⇒ CLIQUE es al
  menos tan difícil como 3-SAT. Reducir CLIQUE a 3-SAT no diría nada
  nuevo si ya sabemos que 3-SAT es NP-completo... salvo que lo hace
  miembro de la familia.

## 4. Por qué la NP-completitud no resuelve nada por sí sola

1. NP-completitud es una **reducción de dificultad**, no una cota
   inferior. Un problema NP-completo podría estar en P sin que se
   contradiga ningún teorema conocido.
2. La lista de Karp (1972) no es una lista de "problemas imposibles";
   es una lista de "problemas equivalentes en dificultad a SAT".
3. Hay problemas NP-completos que admiten algoritmos *prácticos*
   excelentes en instancias reales (los solvers SAT modernos resuelven
   instancias enormes) y problemas en P que son inútiles en la práctica
   (`O(n^{100})`). La clase captura lo asintótico, no la usabilidad.

## 5. Consecuencias lógicas de las hipótesis

| Hipótesis | Consecuencia inmediata | Estado |
|---|---|---|
| `P = NP` | Todos los NP-completos en P; PH colapsa a P | `[ABIERTO]` |
| `P ≠ NP` | Ningún NP-completo está en P | `[ABIERTO]` |
| `NP = coNP` | PH colapsa a `Σ_2`; problemas NP-completos también coNP-completos | `[ABIERTO]` (se conjetura falso) |

## Referencias

- Cook, *The Complexity of Theorem-Proving Procedures*, STOC 1971.
- Levin, *Universal Search Problems*, Problemy Peredachi Informatsii
  (1973; presentado 1965–66).
- Karp, *Reducibility Among Combinatorial Problems*, 1972 (21 problemas).
- Arora & Barak, Cap. 8 (NP-completitud).
