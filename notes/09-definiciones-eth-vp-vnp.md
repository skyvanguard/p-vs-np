# 09 — Definiciones precisas: ETH, VP/VNP y la notación del otoño 2026

> Estado: **Fase 0.5**. Definiciones para que ETH, VP ≠ VNP y P vs NP
> dejen de ser titulares intercambiables. Las fuentes primarias son
> las de `notes/08` (repos de Anthropic/OpenAI, Fortnow, Impagliazzo–
> Paturi). Todo lo que sea claim de 2026 lleva su nivel de verificación.

## 1. Notación asintótica que se usó en 2026

Sea `f, g : ℕ → ℝ≥0` y `n → ∞`.

- `f(n) = O(g(n))`: existe `C` tal que `f(n) ≤ C·g(n)` para `n` grande.
- `f(n) = o(g(n))`: `f(n)/g(n) → 0`. En particular `2^{o(n)}` significa
  que el exponente es **cualquier** función que tiende a 0 por n (p. ej.
  `n/√log n`, `n/log n`, `n^{0.99}`): **subexponencial, pero no
  necesariamente polinómico**. Confundir `2^{o(n)}` con `poly(n)` es
  el error de lectura más común de las noticias de octubre de 2026.
- `f(n) = Ω(g(n))`: existe `c > 0` tal que `f(n) ≥ c·g(n)` para
  `n` grande. `2^{Ω(n)}` es el lenguaje habitual de "se necesita
  tiempo exponencial".
- `f(n) = 2^{Θ(n)}`: tanto `O` como `Ω` de `2^n`.
- **Factor de mejora**: un algoritmo en `2^{o(n)}` mejora sobre todo
  algoritmo `2^{Ω(n)}`, pero puede seguir siendo inútil en la práctica:
  `2^{n/√log n}` para `n = 1000` sigue siendo astronómico. Los
  READMEs primarios lo advierten; este proyecto también.

## 2. La Exponential Time Hypothesis (ETH)

### 2.1 Enunciado

`[CONJETURA — refutada como claim en examen, oct. 2026]`

**ETH** (Impagliazzo–Paturi, 1999; formalizada con Zane, 2001): 3-SAT
sobre `n` variables no se decide en tiempo `2^{o(n)}`. Equivalentemente,
existe `ε > 0` (desconocido) tal que todo algoritmo para 3-SAT
necesita tiempo `Ω(2^{εn})` en el peor caso.

- **Formulación dispersa:** la versión original se enunciaba para
  instancias *dispersas* (número de cláusulas `m = O(n)`, p. ej.
  `m ≤ 5n`). Las refutaciones de 2026 (ver §2.3) tratan el caso
  general k-CNF, así que la distinción disperso/general queda
  absorbida por el resultado, no es un escape técnico.
- ETH es un **refuerzo** de `P ≠ NP` `[TEOREMA: ETH ⇒ P ≠ NP]`:
  si 3-SAT se decidiera en tiempo polinómico, se decidiría en tiempo
  `2^{o(n)}`, contradiciendo ETH. La flecha contraria **no** vale:
  `P ≠ NP` es compatible con algoritmos `2^{o(n)}` para 3-SAT.
  Por tanto, refutar ETH **no** decide P vs NP en ningún sentido.

### 2.2 Por qué ETH organizaba el campo

Décadas de cotas inferiores para TSP, Vertex Cover, SAT con
restricciones, etc., se probaban **asumiendo ETH** (reducciones que
preservan el exponente). Caer ETH no invalida las reducciones como
objetos matemáticos, pero sí las interpretaciones: "X no admite
algoritmo `2^{o(n)}`" deja de poder inferirse de ETH. Viola
(17-nov-2026) y el blog de examen ETH (Impagliazzo–Paturi–Williams)
lo subrayan: las técnicas desarrolladas bajo ETH conservan valor;
lo que cambia es qué se puede concluir de ellas.

### 2.3 La refutación como claim (oct. 2026)

- **OpenAI** (25-oct-2026): algoritmo subexponencial para 3-SAT por
  contracción de redes tensoriales.
- **Claude/Anthropic** (27-oct-2026, `anthropics/formal-math/eth/`):
  algoritmo determinista que **cuenta** las asignaciones de una
  fórmula k-CNF en tiempo
  `2^{O(min{k²·n·log log n / √log n,  k·m / √log m})}`
  (decisión de 3-SAT como caso particular). Enunciados Lean en
  `MainResults.lean` (`ETHIsFalse`, `MainTheorem`), con CI de
  segundo kernel (`nanoda`) y chequeo de axiomas estándar.
- **Estado:** claim formalizado en examen comunitario. No se
  registrará como `[TEOREMA]` en este proyecto hasta completar los
  cuatro pasos de `notes/08` §5.4 (enunciado legible, segundo
  kernel, revisión humana del enunciado, reutilización independiente).

## 3. Circuitos aritméticos y la jerarquía de Valiant

### 3.1 Circuitos aritméticos

Un **circuito aritmético** sobre un cuerpo `F` es un grafo dirigido
acíclico cuyas hojas son variables y constantes de `F`, y cuyos
nodos internos son puertas **suma** (`+`) y **multiplicación**
(`·`). Sin puertas de división. El polinomio calculado en la salida
es el resultado. El **tamaño** es el número de puertas.

Un **circuito frontera** (border circuit) es un circuito aritmético
de tamaño `s` que *aproxima* al polinomio objetivo: el polinomio
calculado coincide con el objetivo salvo términos de grado
descontrolado, o (en la definición estándar) el objetivo es el límite
de polinomios calculados por circuitos de tamaño `s` con parámetros
tendiendo a 0. Los resultados de 2026 se prueban para circuitos
frontera, lo cual es **más fuerte** que para circuitos exactos:
descartar una cota para circuitos frontera implica descartarla para
circuitos ordinarios. (Precaución: la definición exacta varía por
fuente; al releer los papeles de 2026 se fijará la que usen ellos.)

### 3.2 VP y VNP

- **VP** (Valiant): familias de polinomios `f_n` en un número de
  variables polinómico en `n`, de grado polinómico en `n`,
  calculables por circuitos aritméticos de tamaño polinómico en `n`.
  El **determinante** está en VP (algoritmo de Berkowitz, sin
  división). `[TEOREMA]`
- **VNP**: familias de la forma
  `f_n(x) = Σ_{e ∈ {0,1}^m} g_n(x, e)` con `m` polinómico en `n` y
  `(g_n) ∈ VP`: sumas exponenciales de familias VP. El
  **permanente** `PERM(A) = Σ_σ ∏_i a_{i,σ(i)}` está en VNP
  (la suma va sobre las `n!` permutaciones) y es **completo para
  VNP** sobre los reales y, en general, sobre cualquier cuerpo de
  característica ≠ 2 `[TEOREMA, Valiant 1979]`.

### 3.3 La conjetura VP ≠ VNP

`[CONJETURA — refutada como claim en examen, nov. 2026]`

¿Está el permanente en VP? Equivalentemente, `VP = VNP` o
`VP ⊊ VNP`? Es el análogo algebraico de P vs NP, abierto desde
1979. (La "V" honra a Leslie Valiant.)

- **Anthropic/Claude** (23-nov, `vp-vnp/`): el polinomio de **ciclo
  hamiltoniano dirigido** y el permanente (char. ≠ 2) requieren
  `> m^{c (log m)^{1/3}}` puertas para `m` grande, también para
  circuitos aproximantes. Técnica: variante del **espectro
  asintótico de Strassen** (caso por rango, caso por diagonalización);
  sin geometría algebraica (contrariamente al programa GCT de
  Mulmuley–Sohoni).
- **OpenAI** (23–24-nov): cota frontera
  `exp(Ω((log n)^{5/4}))` para una familia explícita de VNP sobre
  todo cuerpo; ciclo hamiltoniano sobre todo cuerpo, permanente fuera
  de característica 2; formalización Lean disponible.
- **Estado:** como ETH, claim formalizado en examen. No es
  `[TEOREMA]` cerrado en este proyecto hasta la auditoría humana
  independiente del enunciado (apéndice Q de Anthropic).

## 6. Formalización propia de ETH (ronda 3, verificada por nanoda)

En `formalization/Formalization/SolutionEth.lean` (Challenge/Solution,
`comparator-eth.json`: PASS):

- `Subexp τ`: `Tendsto (fun n => Real.log (τ n : ℝ) / (n + 1)) atTop (𝓝 0)`
  — equivalente a `τ(n) = 2^{o(n)}` (base irrelevante para `o(·)`).
- `Decides M` / `PolyTime τ`: decider abstracto y cota `(n+1)^k`.
- `ETH` y `ETHFalse` (el claim de oct. 2026), con `eth_iff_not_ethFalse`.
- `polyTime_imp_subexp` y `eth_imp_no_polyTime`: ETH ⇒ no hay decider
  polinómico, demostrados con Mathlib (solo axiomas estándar).

Alcance honesto: el decider y `τ` son abstractos; instanciarlos con
máquinas de Turing de Mathlib es el paso siguiente. Esto formaliza el
contenido lógico exacto de ETH y de su refutación anunciada, no la
prueba de ninguna de las dos.

## 4. Por qué VP ≠ VNP no implica P ≠ NP (versión formal)

`[TEOREMA — argumento de Fortnow, 24-nov-2026]`

1. Todo circuito VP se convierte en un circuito booleano
   AND–OR–NOT de profundidad `O((log n)²)` — o sea, VP ≠ VNP
   implicaría *a lo sumo* una separación booleana para circuitos de
   profundidad logarítmica al cuadrado, no para circuitos generales.
2. La dirección contraria no existe: decidir si un circuito VP
   calcula un polinomio no nulo es aleatoriamente polinómico
   (lema de Schwartz–Zippel), mientras que decidir si un circuito
   AND–OR de profundidad 2 es satisfacible es NP-completo.
   Luego los modelos **no** son comparables por reducción simple.

Conclusión operativa: VP ≠ VNP es un hito de la **complejidad
algebraica**, no un paso deductivo hacia P vs NP. Su interés para
este proyecto es metodológico (una cota "difícil" cayó por una
ruta combinatoria) y de analogía, no de implicación.

## 5. Tabla de correspondencias (y sus límites)

| Mundo booleano | Mundo algebraico | ¿Implicación? |
|---|---|---|
| P | VP | Analogía, no reducción |
| NP | VNP | Analogía, no reducción |
| SAT / 3-SAT | permanente / ciclo hamiltoniano | Analogía de completitud, no reducción |
| P ≠ NP | VP ≠ VNP | **No implican entre sí** (§4) |
| ETH (3-SAT en `2^{Ω(n)}`) | — | Sin análogo directo usado en 2026 |

## Referencias

- Impagliazzo & Paturi, *Complexity of k-SAT*, CCC 1999 (ETH).
- Valiant, *Completeness Classes in Algebra*, 1979 (VP/VNP, permanente).
- Anthropic/Claude, `anthropics/formal-math/eth/` y `/vp-vnp/` (2026).
- OpenAI, *The Exponential Time Hypothesis Is False* (25-oct-2026) y
  *VP and VNP are different* (23-nov-2026).
- Fortnow, *VP ≠ VNP*, Computational Complexity, 24-nov-2026.
- Viola, *What happened in fall 2026: AI and P vs NP*, BLOG@CACM, 17-nov-2026.
