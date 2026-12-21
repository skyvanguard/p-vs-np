# 08 — Estado del arte: otoño 2026 (OpenAI, Claude/Anthropic y humanos)

> Fecha de corte: 2026-12-20. Este documento **corrige** el cuadro de
> `notes/06` (que terminaba en 2009) con lo verificado en fuentes
> primarias durante esta sesión. Regla que se mantiene: un claim de un
> laboratorio no es un teorema hasta que su verificación (Lean + revisión
> humana independiente + reutilización) está documentada. Cada entrada
> lleva su nivel de verificación, no solo su titular.
>
> Fuentes primarias consultadas directamente: repositorios
> `anthropics/formal-math` y `openai/math` (README/Statement),
> blog de Lance Fortnow (24-nov-2026), Viola/CACM (17-nov-2026),
> Quanta (29-oct y 3-dic-2026), ETH Discussion Blog (Impagliazzo,
> Paturi, Williams, 26-oct-2026), arXiv:2608.14673 (auditoría humana
> de los Ten Advances), Scientific American (8-oct-2026).

## 0. Veredicto en una frase

**P vs NP sigue abierto.** En otoño de 2026, OpenAI y Anthropic
(Claude) publicaron, con formalización Lean, refutaciones de la
**Exponential Time Hypothesis (ETH)** y separaciones **VP ≠ VNP**
(la versión algebraica de P vs NP). Son avances reales *como claims
formalizados y en examen*, pero **ninguno implica P = NP ni P ≠ NP**.
Lo que cambió no es la respuesta, sino el método: la prueba asistida
por IA y verificada en Lean ya produjo resultados de primer nivel, y
la comunidad empezó a auditarlos de forma organizada.

## 1. ETH falsa: 3-SAT en tiempo subexponencial (oct. 2026)

### 1.1 Enunciado preciso

La **Exponential Time Hypothesis** (ETH, Impagliazzo–Paturi 1999)
afirmaba que 3-SAT no se decide en tiempo `2^{o(n)}` (n = número de
variables), ni siquiera en instancias dispersas. **No** es P vs NP:
P vs NP solo exige algo superpolinómico; ETH exige lo mucho más
fuerte de que todo algoritmo sea `2^{Ω(n)}`.

- OpenAI, *The Exponential Time Hypothesis Is False* (manuscrito
  25-oct-2026): afirma un algoritmo para 3-SAT en tiempo
  subexponencial, por contracción de redes tensoriales.
- Anthropic/Claude, *A 2^{o(n)} Time Algorithm for 3-SAT*
  (publicado 27-oct-2026; núcleo descubierto 16-oct según Anthropic):
  algoritmo determinista que **cuenta** las asignaciones de fórmulas
  k-CNF en tiempo
  `2^{O(min{k²·n·log log n / √log n,  k·m / √log m})}`,
  es decir, `2^{o(n)}` (y por tanto decide 3-SAT en `2^{o(n)}`).
  El README primario lo dice sin adornos: *"The result is purely
  asymptotic and says nothing about solving formulas in practice."*

### 1.2 Nivel de verificación (honesto)

- Formalización Lean 4 en `anthropics/formal-math/eth/`: enunciados
  en `MainResults.lean` (sobre máquinas de Turing de Mathlib, sin
  pruebas), pruebas en `proof/`, CI con *comparator* (segundo kernel
  independiente `nanoda`) y chequeo de axiomas (solo
  `propext, Classical.choice, Quot.sound`).
- La versión de OpenAI fue "pastorada" por Impagliazzo, Paturi y
  Williams, quienes el 26-oct-2026 declararon explícitamente que
  **su participación "should not be taken as certification of the
  claim"** y abrieron un proceso comunitario de examen
  (`ethdiscussion.blog`). Es decir: examen en curso, no sello final.
- El README de Anthropic advierte lo mismo que siempre: Lean verifica
  las pruebas, pero **nadie (ni máquina) verifica que el enunciado
  Lean diga lo que dice el papel**; eso lo revisa un humano leyendo
  `MainResults.lean` (de ahí el apéndice E que lista diferencias).

### 1.3 Qué significa y qué NO significa

- **Significa:** si la verificación se confirma, 3-SAT admite
  algoritmos subexponenciales y décadas de cotas inferiores basadas
  en ETH (para SAT, TSP, etc.) pierden su fundamento. Viola resume:
  la consecuencia "más ruidosa" es quitar la base de muchos trabajos,
  y la menos obvia es una cota de circuitos `n^{√(log n)}` para una
  función "half-explicit" (no para SAT mismo).
- **NO significa:** P = NP (falta pasar de `2^{o(n)}` a `n^c`),
  ni P ≠ NP (un algoritmo más rápido no prueba que no haya uno
  polinómico), ni que la criptografía caiga.
- **Lección metodológica:** ETH falsa es una **cota superior**
  (un algoritmo). Las barreras de `notes/04` (relativización,
  natural proofs, algebrización) bloquean *pruebas de cotas
  inferiores*, no algoritmos. Por eso un algoritmo subexponencial
  para 3-SAT no contradice ninguna barrera: es la otra cara de la
  moneda.

## 2. VP ≠ VNP: la versión algebraica separada (nov. 2026)

### 2.1 Enunciado

- **VP**: familias de polinomios de grado polinómico calculables con
  circuitos aritméticos de tamaño polinómico (suma y multiplicación;
  sin división). **VNP**: sumas exponenciales de familias VP.
  El **permanente** (determinante sin los signos) está en VNP y es
  completo para VNP (Valiant, 1979); el **determinante** está en VP
  (algoritmo de Berkowitz). "¿PERM ∈ VP?" es el análogo algebraico
  de P vs NP, abierto desde 1979.
- Anthropic/Claude, *VP ≠ VNP over every field* (23-nov-2026): el
  polinomio de ciclo hamiltoniano dirigido y el permanente (fuera de
  característica 2) requieren más de `m^{c (log m)^{1/3}}` puertas
  para m grande, también para circuitos aproximantes. README
  primario, literal: *"This does not settle P vs NP"* y *"no human
  mathematician has checked the proof"* (al publicar).
- OpenAI, *VP and VNP are different* (23-nov-2026): cota de
  circuitos frontera `exp(Ω((log n)^{5/4}))` para una familia
  explícita de VNP sobre todo campo, transferida al ciclo
  hamiltoniano y al permanente (char. ≠ 2); con prueba Lean en su
  repositorio. Sus preprints del 24-nov. (familia 379) la subsumen
  y la fortalecen cuantitativamente.

### 2.2 Por qué NO implica P ≠ NP (el punto que más se tergiversa)

Fortnow (24-nov-2026), con la mayor autoridad en el tema:

1. Los circuitos algebraicos son **mucho más débiles** que los
   booleanos: decidir si un circuito VP calcula un polinomio no nulo
   es aleatoriamente polinómico (Schwartz–Zippel), mientras que
   decidir si un circuito AND–OR–NOT de profundidad 2 es
   satisfacible es NP-completo. Una cota algebraica no se traslada
   gratis a una cota booleana.
2. La técnica usada **no** es geometría algebraica/GCT
   (Mulmuley–Sohoni): es una variante del espectro asintótico de
   Strassen, con un caso por rango y otro por diagonalización.
3. Veredicto de Fortnow: *"the most important computational
   complexity result of the year"*, y a la vez *"settling the P vs
   NP question remains far out of reach"*.

### 2.3 Nivel de verificación

Formalización Lean en `anthropics/formal-math/vp-vnp/` (mismo esquema
Challenge/Solution + comparator + nanoda que ETH) y en
`openai/math/lean/OAI/...`. Como en ETH: Lean comprueba la prueba
*dado el enunciado*; la fidelidad enunciado↔papel (Tabla 3 del
apéndice Q) es trabajo humano pendiente en el momento de la
publicación. La prensa (Quanta, 3-dic) lo resume como
"Lean-verified proofs"; este proyecto lo registra como
**claim formalizado en examen**, no como teorema cerrado, hasta
confirmar la auditoría humana independiente.

## 3. El contexto humano de otoño 2026 (no todo fue IA)

- **3SUM/APSP (5-oct-2026):** Alman & Vassilevska Williams
  (humanos) publican, con ayuda de un modelo interno de Anthropic,
  3SUM en `O(n^{1.9992})` (rompe la conjetura de 3SUM de 1995) y
  APSP en `O(n^{2.99942})`. Formalizado en
  `anthropics/formal-math/3sum-apsp/`. Lección: las conjeturas de
  "barrera cuadrática" usadas para anclar cotas inferiores de
  decenas de problemas caen una tras otra.
- **BPL = L (sept. 2026):** OpenAI afirma la derandomización exacta
  del espacio logarítmico (`L = RL = BPL`); expuesta en el Simons
  Institute por William Hoza (26-oct-2026). Un resultado humano de
  derandomización que, de confirmarse, cambia el paisaje de P vs
  espacio, no P vs NP directamente.
- **Auditoría humana de los Ten Advances (1-ago-2026):**
  arXiv:2608.14673 (Sienicki & Sienicki, v3 9-sept) revisa 18
  revisiones por capítulo: **ningún error sustantivo confirmado
  queda en los resultados principales examinados**, pero la
  profundidad varía, hay dependencias solo parcialmente comprobadas
  y el capítulo 8 recibió una petición de revisión mayor.
  Scientific American (8-oct) añade el contrapeso: del volcado de
  >700 manuscritos de 6-oct, **no todos** pasaron por Lean y
  **algunos fueron retractados** tras encontrar errores externos.
  → Los "Ten Advances" (curados, 1-ago) y el volcado masivo
  (6-oct) **no** son lo mismo; hay que citarlos por separado.
- **Examen comunitario de ETH:** Impagliazzo–Paturi–Williams
  organizaron el proceso de escrutinio y, ya el 1-nov, terceros
  probaban en Lean enunciados derivados desde los teoremas de
  Anthropic. Es el primer modelo visible de "verificación
  distribuida" para resultados generados por IA.

## 4. Rumores descartados (registro de falsación)

| Rumor | Veredicto | Evidencia |
|---|---|---|
| "OpenAI/Claude resolvieron P vs NP" | **Sin fundamento** | Ningún laboratorio lo anunció; Clay sigue listando el problema como abierto; Fortnow y Quanta lo desmienten explícitamente. |
| "Claude rompió la criptografía / factoriza" | **Sin fundamento** | El resultado de lattices (noviembre) es un algoritmo cuántico cuasi-polinómico "galáctico" para un problema concreto, no factorización de RSA en uso. |
| "Los modelos internos prueban que P = NP" | **Sin fundamento** | Afirmaciones atribuidas a fuentes anónimas (p. ej. comentarios de blog). No entran en este proyecto. |
| Preprints arXiv que afirman P = NP (p. ej. 2508.13166, 2606.03194) | **No verificados** | Sin revisión ni formalización; se archivan como ruido, no como literatura. |

## 5. Qué es reutilizable para ESTA investigación

1. **El método de formalización, no el titular.** El esquema
   `Challenge.lean` (enunciado corto, solo Mathlib) + `Solution.lean`
   + *comparator* con segundo kernel (`nanoda`) + apéndice de
   correspondencia enunciado↔papel + CI, es directamente adoptable
   para nuestra Fase 5. Requisitos previos locales: instalar
   `elan`/Lean (no está en esta máquina; ver `PLAN.md`, Fase 0.5).
2. **Técnicas nuevas a estudiar (no a copiar):**
   - *Contracción de redes tensoriales* como paradigma algorítmico
     para contar/decidir 3-SAT (ETH). Nuestro DPLL es `2^n` en el
     peor caso; la pregunta de investigación es qué parte de la idea
     tensorial se puede entender con un juguete experimental.
   - *Espectro asintótico + rango + diagonalización* para cotas
     algebraicas (VP ≠ VNP), sin geometría algebraica. Es el primer
     ejemplo moderno de que una cota "difícil" puede caer por una
     ruta combinatoria, no por GCT.
3. **Regla de barreras actualizada:** las barreras son
   *específicas del modelo* (circuitos booleanos generales vs.
   circuitos algebraicos vs. algoritmos). Una cota algebraica o un
   algoritmo no contradice BGS/RR/AW; lo que hay que verificar es
   **a qué modelo se aplica cada barrera** antes de descartar una ruta.
4. **Procedimiento de confianza para claims de IA:** (a) enunciado
   Lean legible por humanos, (b) build con segundo kernel,
   (c) revisión humana independiente del enunciado, (d) reutilización
   independiente. Lo que falte de estos cuatro pasos baja el nivel
   de confianza, aunque el build pase.
5. **Lo que NO se puede reutilizar:** acceso a los modelos internos
   de OpenAI/Anthropic (no públicos). Toda la ruta de este proyecto
   debe funcionar con herramientas abiertas: repositorios públicos,
   Lean/Mathlib, y revisión humana propia.

## 6. Cómo seguimos (ruta revisada)

- **Fase 0.5 (inmediata):** absorber este documento. Añadir a
  `notes/`: definiciones precisas de ETH, VP/VNP y de la
  notación `2^{o(n)}`; instalar Lean/elan en un entorno aislado y
  hacer el primer `lake build` de un proyecto pequeño (no Mathlib
  completo al principio). Estudiar `eth/README.md` y
  `vp-vnp/README.md` como plantilla de formalización.
- **Fase 1 (revisada):** formalizar primero **ETH** (su enunciado es
  corto y ya tiene formalización de referencia) y luego Cook–Levin.
  El ETH es el mejor "puente" entre 50 años de teoría clásica y
  2026, y ya sabemos que su refutación (si se confirma) cambia las
  cotas que podemos esperar para SAT.
- **Fase 4 (revisada):** el laboratorio deja de ser solo DPLL:
  comparar DPLL contra una implementación juguete de contracción
  tensorial (o, si eso es inviable, documentar por qué) y registrar
  la distancia entre `2^n`, `2^{o(n)}` y `n^c` en los datos.
  Sigue prohibido extrapolar a pruebas.
- **Fase 3 (revisada):** reevaluar cada estrategia con la pregunta
  "¿qué aprendió el otoño de 2026 de esta familia?" (p. ej.:
  las cotas booleanas siguen siendo el cuello de botella; las
  algebraicas acabaron de caer por una ruta no-GCT; los algoritmos
  subexponenciales para SAT ya existen como claim).
- **Criterio de éxito de esta fase:** un investigador nuevo puede
  distinguir en 10 minutos entre ETH, VP ≠ VNP y P vs NP, y sabe
  exactamente qué verificación falta para cada uno.
