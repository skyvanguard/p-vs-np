# 05 — Estrategias vivas y por qué son difíciles

> Estado: **borrador fundacional (Fase 3 en curso)**. Actualización 2026: ver
> `notes/08` — ETH falsa (claim formalizado) y VP ≠ VNP (claim formalizado)
> cambian el paisaje de las familias 1–2, pero no cierran P vs NP.
> Veredictos
> provisionales; cada familia se reevaluará al releer su literatura
> primaria. Regla de oro: ninguna familia se declara "viable" sin
> pasar el filtro de `notes/04` (relativización / natural proofs /
> algebrización).

## 0. La asimetría fundamental

Probar `P ≠ NP` exige una cota inferior **para todos los algoritmos**
posibles, no solo para los conocidos. Probar `P = NP` exige exhibir
un algoritmo polinómico para SAT (o un NP-completo). La segunda tarea
es, en principio, una sola construcción; la primera es una afirmación
universal sobre un espacio infinito de programas. La evidencia práctica
(SAT resiste décadas de optimización; la criptografía de clave pública
descansa sobre problemas NP-duros) apunta a `P ≠ NP`, pero eso es
`[HEURÍSTICA]`, no un argumento.

## 1. Cotas inferiores de circuitos

**Idea:** todo algoritmo de tiempo `T(n)` genera circuitos de tamaño
`O(T(n) log T(n))`. Si toda función NP-completa requiere circuitos de
tamaño superpolinómico, entonces `P ≠ NP` (de hecho, algo más fuerte:
la cota de circuitos es más débil que la de tiempo, pero basta).

**Dificultad:** §4 de `notes/02` + barrera de natural proofs
(`notes/04`, §2). Es la ruta más directa y la más bloqueada.

**Estado:** `[ABIERTO]` — superpolinómica para funciones explícitas
solo en clases restringidas. Veredicto provisional: **parcial, muy
difícil; sin resultado parcial de alcance general conocido.**

**Primer escalón formalizado (ronda 6, nanoda PASS):** cota inferior
de árboles de decisión para PARITY (`depth_ge_length_of_parity` en
`formalization/Formalization/SolutionDecisionTree.lean`): todo árbol
que calcula la paridad de `n` variables distintas tiene profundidad
≥ `n` (argumento adversario vía `tracePath`). Es una cota en un
modelo restringido — la técnica que hay que escalar a circuitos
es exactamente el cuello de botella de las barreras (`notes/04`).

## 2. Complejidad de pruebas (proof complexity)

**Idea:** una fórmula insatisfacible solo puede refutarse mediante un
sistema de prueba (resolución, álgebra, cálculo de secuentes, etc.).
Cotas inferiores de tamaño de refutación para familias explícitas de
fórmulas insatisfacibles implican que ciertos algoritmos de búsqueda
necesitan tiempo exponencial, y, con trabajo adicional, que ningún
algoritmo polinómico decide SAT.

**Ventaja:** trabaja con sistemas concretos (no relativiza de forma
trivial). **Dificultad:** hay sistemas de prueba muy potentes
(p. ej., cálculo de secuentes + polinomios) para los que no se conocen
cotas inferiores superpolinómicas para familias explícitas; y pasar de
"este sistema es débil" a "todo algoritmo es lento" requiere
simulaciones que son, a su vez, abiertas.

**Estado:** `[ABIERTO]` con resultados sólidos para sistemas débiles
(resolución, etc.). Veredicto: **ruta activa; el puente "pruebas →
todos los algoritmos" es el punto crítico.**

## 3. Métodos algebraicos y aritméticos

**Idea:** estudiar la complejidad de polinomios (circuitos aritméticos)
como proxy de la booleana; explotar que las funciones booleanas se
embeben en álgebras (p. ej., sobre `ℝ` o campos finitos).

**Dificultad:** barrera de algebrización (`notes/04`, §3): si el
argumento solo usa álgebra, probablemente algebriza. Además, las
cotas aritméticas conocidas no se trasladan automáticamente a cotas
booleanas.

**Estado:** `[ABIERTO]`. Veredicto: **parcial; exige estructura
concreta más allá del álgebra genérica.**

## 4. Métodos probabilísticos, conteo y estructura

**Idea:** contar / estimar el número de asignaciones, usar
probabilidades, entropía, expansores, estructura de la fórmula.

**Dificultad:** el conteo da existencia de funciones difíciles, no
dificultad de SAT concreto (véase `notes/02` §6). Los métodos
probabilísticos suelen relativizar o naturalizarse.

**Estado:** `[ABIERTO]`. Veredicto: **útil para subproblemas y para el
laboratorio experimental (Fase 4), no como estrategia de prueba global
por sí sola.**

## 5. Rutas descartadas o improbables (con fundamento)

- **"SAT es difícil en la práctica, luego `P ≠ NP`"** — no es un
  argumento: la complejidad es asintótica y la práctica es finita.
  `[HEURÍSTICA]` solo.
- **"Conteo de algoritmos vs. número de funciones"** — prueba que
  existen funciones difíciles, no que SAT lo sea. (Error clásico.)
- **"Si `P = NP` la criptografía caería"** — argumento de
  consecuencias, no de imposibilidad. La criptografía descansa sobre
  conjeturas, no teoremas.
- **Pruebas que no mencionan las barreras** — sospechosas por
  construcción: si la prueba fuera correcta y genérica, contradiría
  BGS / RR / AW. La carga de la prueba es mostrar *cómo* elude cada
  barrera. (Esta regla se aplicará a cualquier preprint evaluado.)

## 6. Por qué "P = NP" es, hoy, la hipótesis menos plausible

`[HEURÍSTICA]` (no teorema): décadas de trabajo de miles de
investigadores no han producido un algoritmo polinómico para SAT ni
para ningún NP-completo; los solvers modernos mejoran en constantes y
heurísticas, no en exponente asintótico; y la mayoría de las
conjeturas estructurales relacionadas (PH no colapsa, etc.) son
consistentes con `P ≠ NP`. Nada de esto es una demostración, y debe
mantenerse etiquetado como intuición.

## Referencias

- Arora & Barak, Cap. 8–9 (circuitos y cotas inferiores).
- Papadimitriou, Cap. 14–15 (circuitos, complejidad de pruebas).
- Aaronson, *The Leaps of Reason* (contexto de las estrategias).
