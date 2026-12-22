# 11 — Auditoría de modelos: P, NP, ETH y eficiencia (rama de verificación)

> Estado: **auditoría local, 2026-12-21**. Sigue `notes/10` pasos 2–4.
> Todo lo formalizado aquí compila con `lake build` y usa solo los
> axiomas estándar (`propext`, `Classical.choice`, `Quot.sound`).
> Ningún resultado de esta nota prueba ni refuta P vs NP ni la ETH
> matemática. La rama es `agent/verificacion-hoja-de-ruta`.

## 1. Qué estaba mal (y qué se demostró de ello)

### 1.1 `Definitions.InNP` no es NP

`InNP L V p` exige solo corrección: completitud y solidez para un
verificador booleano `V` y una cota de certificado `p`. No hay cota
de tiempo de ejecución del verificador (y `polyBound` no se usa).
Consecuencia formal, ya existente: `deterministic_implies_InNP`
prueba que **todo** `L` es `InNP` (con `V x _ = L x`, `p = 0`).
Por tanto `InNP` no distingue clases de complejidad. Se añadió un
aviso de fidelidad en la cabecera de `Definitions.lean`.

### 1.2 La ETH abstracta es refutable *tal como estaba formalizada*

En `EthDefs`, `Decides M` y `Subexp τ` son independientes: `τ`
es una función libre, sin relación con `M`. Formalizado:

- `SolutionEth.subexp_const_one` : `Subexp (fun _ => 1)`.
- `SolutionEth.exists_classical_decider` : existe un decisor
  booleano de satisfacibilidad (por `Classical`).
- `SolutionEth.not_ETH_abstract` : `¬ ETH` abstracta, emparejando
  ese decisor con `τ ≡ 1`.

Esto **no** refuta la ETH matemática: refuta la formalización
abstracta, donde `τ` puede ser constante sin medir nada. Es el
contraejemplo que pedía `notes/10` paso 2.

### 1.3 El tiempo ya existía en el modelo de máquinas, pero no se usaba

`CookLevinDefs.AcceptingTrace M input T` liga `T` a una cadena de
`T` pasos `Step`. `NP_Language` ya usaba ese modelo con cota
polinómica `Tbound`. Faltaba la versión de P y una ETH sobre esa
medida.

## 2. El modelo vinculado a la máquina (`MachineTimeDefs.lean`)

- `Deterministic M`: a lo sumo una transición por (estado, símbolo).
- `PolyTimeBound Tbound`: `∃ k, ∀ n, Tbound n ≤ (n + 1) ^ k`
  (misma forma que `NP_Language`).
- `InP L`: máquina válida y determinista, `Tbound` polinómica y
  `L input = true ↔ AcceptingTrace M input (Tbound input.length)`.
- `InNP_machine L`: igual sin determinismo.
- `InP_imp_InNP_machine`: P ⊆ NP en este modelo (misma máquina y
  misma cota de pasos).
- `DecidesCNF_inTime M enc Tbound`: `Satisfiable φ ↔
  AcceptingTrace M (enc φ) (Tbound (enc φ).length)`. La medida de
  tamaño es la **longitud de la codificación**; declarar otra medida
  (variables, cláusulas) es una decisión explícita, no un detalle.

`EthDefs.ETH_machine` / `ETHFalse_machine` usan `DecidesCNF_inTime`.
`SolutionEth.eth_machine_imp_no_polyTime` (ETH ligada ⇒ sin decisor
polinómico en pasos) y `eth_machine_iff_not_ethFalse_machine` están
demostrados. Como en el caso abstracto, son implicaciones lógicas:
no prueban la ETH ni su refutación.

## 3. Eficiencia de Cook–Levin: cotas de tamaño probadas

En `SolutionCookLevin.lean` (tras restaurar el build corrigiendo
`exactlyOne_length_le`: el primer término es una lista singleton
`[vars.map …]`, no un `map` desnudo):

- `stateClauses_length_le`, `headClauses_length_le`,
  `symClauses_length_le` (preexistentes).
- **Nuevas:** `initialClauses_length_le` (≤ `2 + |input| + (T+1)`),
  `acceptClauses_length_le` (≤ 1),
  `transitionClauses_length_le` (≤ `T · |states|² · |symbols|² · Pmax²`),
  `frameClauses_length_le` (≤ `T · |states| · |symbols|² · Pmax²`),
  `headContinuityClauses_length_le` (≤ `T · Pmax²`).
- **`encode_length_le`**: la longitud de `encode M input T` es ≤ la
  suma de las ocho cotas. Es polinómica en `T`, `Pmax input T` y los
  tamaños fijos de la máquina.

`encode` es una función computable por construcción (solo
`flatMap`/`filter`/`map` y el booleano decidible `hasTransitionB`).

### Colapso a una única potencia (hecho, ronda 2)

En `formalization/Formalization/CookLevinEfficiency.lean`
(sin `Classical.choice`: `#print axioms` da solo `[propext, Quot.sound]`):

- `encode_length_le_pow`: si `T ≤ (n + 1) ^ k`, entonces
  `(encode M input T).length ≤ C * ((n + 1) ^ (k + 1)) ^ 3`, con
  `C` explícita en `|states|` y `|symbols|`. La idea: `B = (n+1)^(k+1)`
  domina a `n+1` y a `T`, y a `Pmax = n+T+1` salvo un factor 3;
  cada término de `encode_length_le` es ≤ su constante por `B³`.
- `encode_length_le_poly`: forma estándar `∃ C K, ≤ C * (n + 1) ^ K`
  (con `K = 3(k+1)`).
- `encode_length_le_poly_of_NP_Language`: corolario para `NP_Language`:
  la codificación de la traza de un lenguaje en NP (modelo de
  máquinas) tiene tamaño polinómico en `n`, con constantes
  dependientes del lenguaje.

### Trabajo estructural para las familias de `exactlyOne` (hecho, ronda 3)

En `formalization/Formalization/CookLevinWork.lean`:

- Modelo de coste definido por las operaciones de lista de
  `CookLevinDefs`: una pasada (`map`/`filter`) cuesta la longitud
  de la lista; `flatMapWork` = pasada exterior + trabajo interior
  por elemento; construir una cláusula cuesta su longitud.
  Lemas genéricos `sum_map_le` y `flatMapWork_le`.
- `exactlyOneWork_le`, `stateClausesWork_le`,
  `headClausesWork_le`, `symClausesWork_le` y
  `exactlyOneFamiliesWork_le_pow`: el trabajo de las tres familias
  basadas en `exactlyOne` es ≤ `C * ((n+1)^(k+1))^3` cuando
  `T ≤ (n+1)^k`. Axiomas: solo `[propext, Quot.sound]`.
- `symVar_lt` (en `SolutionCookLevin.lean`): cota superior para
  los índices de variable de símbolo, que faltaba.

### Qué falta para cerrar la obligación (honesto)

1. Extender el modelo de trabajo a las familias restantes
   (`initial` / `accept` / `transition` / `frame` /
   `headContinuity`): mismo patrón `flatMapWork`, con trabajo
   interior acotado por `Pmax`, `|states|`, `|symbols|` y el
   coste de `hasTransitionB` (pasada sobre `M.trans q s`, acotada
   por la validez de la máquina). Aún no formalizado.
2. Relacionar el modelo de trabajo con pasos de una máquina de
   Turing: o una máquina del modelo `Machine` que compute
   `encode` con traza polinómica, o una simulación estándar
   (pasada sobre lista → bucle polinómico, aritmética acotada →
   pasos polinómicos). Este paso meta **no está formalizado**;
   el modelo de trabajo por sí solo no es una máquina.
3. Re-evaluar el corolario `np_language_iff_sat` con el tamaño
   polinómico de arriba y, cuando exista, el tiempo de
   construcción, para enunciar "reducción polinómica" sin reservas.

## 4. CLIQUE: representación finita explícita (`CliqueEfficiency.lean`)

`sat_iff_clique` trabajaba con el predicado `Adjacent` y una función
total `f : Nat → Nat`, sin grafo finito ni cota de tamaño.

- `vertices φ` (`verticesOf n`): `(i, p)`, `i < φ.length`, `p < 3`;
  `vertices_length`: `= 3 · φ.length`; `mem_vertices` caracteriza
  la pertenencia.
- `adjacentB`: adyacencia booleana computable por inspección de
  `litAt` (sin `Classical`); `Adjacent_iff_adjacentB` la liga a la
  definición original.
- `edges φ`: pares de vértices adyacentes; `edges_length_le`:
  `≤ (3 · φ.length)²`.

La corrección de la reducción no se tocó; esto certifica solo la
finitud y el tamaño de la representación.

## 5. Ronda 4: trabajo de las 5 familias restantes (`CookLevinWork.lean`)

El modelo de trabajo de las rondas 3 se extendió a las 5 familias
restantes, todas con el mismo enfoque honesto (coste estructural de
las operaciones de lista, no pasos de máquina):

- `initialClausesWork_le` (≤ `2 + 2·|input| + (T+1)`) y
  `acceptClausesWork ≤ 1`: costes directos.
- `transitionMainWork_le`: absorción nivel a nivel (`h0`–`h5`,
  constantes 8, 16, 32, 64, 128, 256) de los `+1` de cada
  `flatMapWork`, cerrada por `hY` y la absorción del nivel `T`
  (constante final 1024). `transitionClausesWork` añade el coste de
  `hasTransitionB`, acotado por un parámetro `Tm` **explícito**
  (longitud máxima de `(M.trans q s).length`), porque
  `Machine.Valid` no lo acota.
- `frameClausesWork_le` (constante 224) y
  `headContinuityClausesWork_le` (constante 512): mismas técnicas
  (`mul_add_one_le_succ`, `mul_succ_add_one_le` para la forma
  `a·(X+1)+1`, y el lema `one_le_mul_of_pos` para los side-goals
  `1 ≤ X` no lineales).
- `encodeWork_le`: forma suma de las 8 familias, análoga a
  `encode_length_le`. `encodeWork_le_pow`: colapso a
  `C * ((n+1)^(k+1))^3` con `C` explícita en los tamaños de la
  máquina y `Tm`.

Verificación: `lake build` EXIT 0 (8726 jobs); `#print axioms` de
`encodeWork_le`, `encodeWork_le_pow`, `transitionMainWork_le`,
`frameClausesWork_le`, `headContinuityClausesWork_le` e
`initialClausesWork_le`: solo `[propext, Quot.sound]`. Sigue sin
formalizarse la simulación por máquina: `encodeWork` mide trabajo
estructural, no pasos de `Machine`.

## 6. Ronda 5: primer lema de simulación (`CookLevinSimulation.lean`)

El modelo de trabajo (`CookLevinWork`) mide coste estructural de
operaciones de lista. Para no repetir el defecto de vacuidad de
`InNP` (un coste abstracto que no mide nada), la simulación por
máquina se formaliza desde primitivas concretas del modelo de
`CookLevinDefs`, no con una función de coste postulada.

- `scanRightMachine L`: máquina determinista (2 estados, símbolos
  `List.range L`) que avanza a la derecha sin escribir y acepta
  al leer el blanco. `scanRightMachine_valid` (para `1 ≤ L`) y
  `scanRightMachine_deterministic`.
- `scanRight_acceptingTrace`: traza explícita `scanTrace` que
  acepta en exactamente `input.length + 1` pasos, bajo la hipótesis
  de que los símbolos de la entrada están en `(0, L)` (el blanco
  `0` marca el final). Apoyada en `tapeAt_mem`, `updateTape_tapeAt`
  y `tapeAt_length`.
- `scanSteps_le_flatMapWork`: ese número de pasos es dominado por
  el coste de una pasada del modelo de trabajo (`flatMapWork`
  cuenta `l.length`) más un paso de aceptación.

Esto es el caso base (escaneo). No se afirma que `encode` completo
sea computable por `Machine` en tiempo polinómico: faltan los
contadores de índices y la simulación de `hasTransitionB`.
Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
estándar, sin `sorryAx`.

### Ronda 6: append y contador unario (mismo archivo)

- `appendMachine L c`: como `scanRightMachine`, pero al leer el
  blanco escribe `c` y acepta. `append_acceptingTrace` da una
  traza explícita `appendTrace` de `input.length + 1` pasos;
  `appendMachine_valid` y `appendMachine_deterministic` acompañan.
- Corolario de contador unario: `appendMachine 2 1` sobre
  `List.replicate k 1` acepta en `k + 1` pasos y termina con la
  cinta `List.replicate (k + 1) 1` (`increment_acceptingTrace`,
  `increment_final_config`, con `updateTape_replicate_length`).
  Es el primer paso hacia los contadores de índices de `encode`.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 7: marcar celdas (mismo archivo)

- `markMachine L`: escribe `2` sobre cada `1` al avanzar y acepta
  al leer el blanco. `mark_acceptingTrace` da una traza explícita
  `markTrace` de `k + 1` pasos sobre `List.replicate k 1`, con las
  primeras `t` celdas marcadas tras `t` pasos. Los lemas de cinta
  `updateTape_replicate_mark`, `tapeAt_replicate_append` y
  `tapeAt_replicate_zero` sostienen la traza.
- Es la mitad de un contador con retorno: falta la máquina que
  desmarca y vuelve al origen, y la simulación de `hasTransitionB`.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 8: incremento con retorno (mismo archivo)

- `incrementReturnMachine L`: estado `0` marca `1` como `2` y
  acepta-incrementa al leer el blanco; estado `1` desmarca `2`
  como `1` retrocediendo y acepta al leer un `1`. Traza explícita
  `incrementReturnTrace` por fases: marcado/incremento (`t ≤ k`),
  retorno desmarcando (`k + 1 ≤ t ≤ 2 * k + 1`) y configuración
  final aceptante. `incrementReturn_acceptingTrace` acepta en
  `2 * k + 2` pasos; `incrementReturn_final_config` da la cinta
  final `List.replicate (k + 1) 1` con el cabezal en `0`.
- Es el contador unario con retorno que una máquina de índices
  necesita para escribir en una posición y volver al origen.
  Queda la simulación de `hasTransitionB` (buscar en una tabla de
  transiciones dada en la cinta) para simular `encode` completo.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 9: verificar una entrada de transición (mismo archivo)

- `checkTransitionMachine (q' s' p p')`: verifica una entrada
  codificada como `[q', s', moveCode mv, 0]` en exactamente `4`
  pasos (estados `0`–`3`, acepta en `4`, rechaza en `5`).
  `checkTransition_acceptingTrace` formaliza la completitud.
  Ronda 10: `checkTransition_sound` formaliza la sonoridad — toda
  traza aceptante de longitud `4` fuerza las cuatro lecturas
  (`tapeAt input 0 = q'`, `tapeAt input 1 = s'`,
  `moveHead p (moveOfCode (tapeAt input 2)) = p'`,
  `tapeAt input 3 = 0`) — apoyada en que la máquina siempre
  reescribe el símbolo leído (`checkTransitionMachine_trans_snd`,
  `tapeAt_updateTape_tapeAt`).
- `hasTransitionB_of_mem`: si una transición de `M.trans q s`
  coincide con el objetivo, `hasTransitionB` es `true`. La cota de
  trabajo de `transitionClausesWork` acota el número de entradas a
  comprobar por `Tm`, y cada comprobación es una entrada verificada
  por esta máquina.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 11: composición de máquinas (mismo archivo)

- `composeMachine M1 M2`: estados de `M1` seguidos de los de
  `M2` desplazados por `M1.states.length`; el estado de
  aceptación de `M1` pasa al inicio de `M2` con un paso de
  handoff (`Stay` reescribiendo el símbolo leído). Probadas
  `composeMachine_valid`, `composeMachine_deterministic` y
  `composeMachine_acceptingTrace` (si `trace1` acepta en `T1`
  pasos sin visitar la aceptación antes y `trace2` acepta en
  `T2` pasos desde el mismo cabezal y la cinta del handoff, la
  traza compuesta acepta en `T1 + 1 + T2` pasos).
- Es la infraestructura para construir una máquina que calcule
  `encode` a partir de los primitivos (escaneo, append, mark,
  incremento con retorno y verificación). Queda la construcción
  misma, que requiere además contar índices y escribir cláusulas.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 12: primera composición de primitivos (mismo archivo)

- `incrementThenAppend_acceptingTrace`: `composeMachine
  (incrementReturnMachine 3) (appendMachine L c)` acepta sobre
  `List.replicate k 1` en `3 * k + 5` pasos; la máquina segunda
  arranca en el cabezal `0` que la primera deja al volver al
  origen, y la cinta del handoff coincide por reescribir el
  símbolo leído (`updateTape_tapeAt`).
- `incrementThenAppend_final_config`: la cinta final es
  `List.replicate (k + 1) 1 ++ [c]` con estado desplazado `4`.
- Demuestra que `composeMachine_acceptingTrace` se instancia con
  dos primitivos reales. Queda la máquina que calcule `encode`
  completo (contadores de índices y escritura de cláusulas).

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 13: anexar desde un cabezal arbitrario y doblado (mismo archivo)

- `appendTraceFrom` / `appendFrom_trace_components`: la traza de
  `appendMachine` desde un cabezal `h0 ≤ input.length` (componentes
  de traza, sin exigir cabezal inicial `0`).
- `appendTwice_acceptingTrace`: `composeMachine (appendMachine 2 1)
  (appendMachine 2 1)` acepta sobre `List.replicate n 1` en
  `(n + 1) + 1 + ((n + 1) - n + 1)` pasos: el segundo anexado
  parte del cabezal que el primero deja. Es la plantilla para
  iterar `composeMachine` (p. ej., anexar `c` veces o contar
  índices en unario).

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 14: iteración general de `composeMachine` (mismo archivo)

- `appendManyMachine c`: identidad si `c = 0`; si no, la
  composición de `appendManyMachine c` con un `appendMachine`.
  `appendMany_trace_components` prueba por inducción la traza
  completa (`appendManyTrace`, `appendManySteps`, cabezal final
  `appendManyFinalHead`) con sus cotas de no-aceptación
  prematura y de estados; `appendMany_acceptingTrace` es el
  corolario. Se extrajo `composeTrace_steps` de la prueba de
  `composeMachine_acceptingTrace` para reutilizar los pasos.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 15: escribir una lista de literales (mismo archivo)

- `writeListMachine xs L`: escribe la lista `xs` sobre cinta en
  blanco, un símbolo por paso, sin depender del símbolo leído.
  `writeListMachine_acceptingTrace` acepta en `xs.length + 1`
  pasos sobre `List.replicate xs.length 0`. Es la base para
  escribir cláusulas: una familia de `encode` es una lista de
  listas de literales.

Verificación: `lake build` EXIT 0 (8727 jobs); `#print axioms`
de los teoremas nuevos: estándar, sin `sorryAx`.

### Ronda 16: escritura sobre cinta arbitraria y composicion de escrituras (mismo archivo)

- writeListTraceOn input xs h0: generalizacion de writeListTrace
  a cinta inicial arbitraria. La cinta en cada paso es
  take h0 input ++ xs.take t ++ drop (h0 + t) input; la rama final
  aplica updateTape al simbolo leido (aceptacion definicional).
  Lemas auxiliares: drop_succ_eq, updateTape_append,
  updateTape_zero, updateTape_take_append,
  updateTape_take_append_drop, drop_replicate_aux.
- writeListOn_step / writeListOn_step_accept (con
  h0 <= input.length), writeListOn_trace_components y
  writeListOn_acceptingTrace: writeListMachine acepta desde
  cualquier cinta inicial en xs.length + 1 pasos.
- writeListConcat_acceptingTrace / writeListConcat_final_config:
  la composicion de writeListMachine xs L seguida de
  writeListMachine ys L (via composeMachine_acceptingTrace)
  acepta en (xs.length + 1) + 1 + (ys.length + 1) pasos y deja la
  cinta xs ++ ys ++ [0]. Es el primer paso hacia escribir las 8
  familias de encode una tras otra; quedan los contadores de
  indices (stateVar/headVar/symVar) y hasTransitionB.

Verificacion: lake build EXIT 0 (8727 jobs); #print axioms de
los teoremas nuevos: [propext, Quot.sound] o
[propext, Classical.choice, Quot.sound]; sin sorry fuera de los
Challenge intencionales; git diff --stat -- 'Formalization/Challenge*'
= 0.

### Ronda 17: capa de algebra ComputesInSteps (CookLevinAlgebra.lean)

Re-scope previo: el Challenge (ChallengeCookLevin.lean) solo exige
completitud (encode_sat_of_acceptingTrace, ya probada). La
computabilidad polinomica de encode por una maquina es una
obligacion de la hoja de ruta, no del enunciado; su forma correcta
es existencial: existe M y t con ComputesInSteps M encode t y
PolyTimeBound t. No se construye la maquina monolito.

- ComputesInSteps P M f h lb t: desde cualquier cabezal h0 <=
  input.length sobre cintas admisibles P input, la maquina acepta
  en <= t h0 input.length pasos, con cabezal final h h0 input.length,
  cinta final f h0 input de longitud exacta lb h0 input.length, sin
  aceptar antes ni salir de sus estados. P restringe las cintas
  admisibles (appendMachine exige simboles > 0).
- composeMachine_trace_components: composicion de trazas desde
  cabezal arbitrario (generaliza composeMachine_acceptingTrace a
  componentes; los pasos se delegan en composeTrace_steps, que no
  depende del cabezal inicial).
- ComputesInSteps.compose: preserva la interfaz componiendo f,
  h, lb y sumando t1 + 1 + t2, bajo hdom (la salida de la primera
  es admisible para la segunda) y hh1 (el cabezal final de la
  primera queda estrictamente dentro de su cinta).
- Instancias: writeListMachine_computesInSteps (cualquier cinta
  inicial) y appendMachine_computesInSteps (cintas sin blancos).
  writeListConcat_computesInSteps demuestra el algebra sobre la
  composicion de dos escrituras de la ronda 16: cabezal final
  h0 + xs.length + ys.length y cota independiente de la longitud
  de la entrada.

Verificacion: lake build EXIT 0 (8728 jobs); #print axioms de los
teoremas nuevos: [propext, Quot.sound] o
[propext, Classical.choice, Quot.sound]; sin sorry en el archivo;
diff de Challenge = 0. Pendiente: instanciar la interfaz para las
otras primitivas (scan, checkTransition como decisor) y definir
la codificacion de Lit a simbolos para enunciar el capstone sobre
encode.

### Ronda 18: codificacion de literales, scanRightMachine y capstone parqueado

- litSym (v, b) := 2 * v + (1 si b) + 1: inyectiva (litSym_inj) y
  positiva (litSym_pos). encodeSym M input T es encode aplanado con
  litSym; encodeSym_length reduce su longitud a la suma de las
  longitudes de las clausulas, y encodeSym_pos garantiza simboles
  > 0 para las primitivas de escaneo.
- scanRightMachine_computesInSteps: nueva traza scanTraceFrom desde
  cabezal h0 (escanea hasta input.length y anexa un blanco),
  instanciada en ComputesInSteps sobre cintas sin blancos.
- checkTransition_decides: checkTransitionMachine empaquetado como
  decisor (completitud + sonoridad en una equivalencia sobre
  AcceptingTrace de longitud 4), no como funcion de cinta.
- CookLevinCapstone.lean (nuevo): objetivo parqueado
  EncodeComputesGoal con firma completa (existe Menc determinista
  con ComputesInSteps sobre encodeSym Msrc input (Tbound input.length)
  y cotas PolyTimeBound), mas el corolario condicional
  EncodeComputesGoal_imp_polyTimeBound. Sin sorry: el objetivo es
  una definicion de Prop. Subobjetivos pendientes listados en el
  archivo y en notes/07 (entrada 27).

Verificacion: lake build EXIT 0 (8729 jobs); #print axioms de los
teoremas nuevos: [propext, Quot.sound] o
[propext, Classical.choice, Quot.sound]; sin sorry en los archivos
nuevos; diff de Challenge = 0.

### Ronda 19: algebra PolyTimeBound, puente encodeSym y corolario de pago

1. Algebra de PolyTimeBound (MachineTimeDefs.lean): PolyTimeBoundC
   (con factor constante C: sin el, PolyTimeBound_add es falsa en
   n = 0, donde (0 + 1) ^ k = 1) con add, mul, comp, const_mul y
   mono, mas PolyTimeBound_imp_PolyTimeBoundC y el lema clave
   pow_le_pow_of_le_add_one. PolyTimeBound2 (uniforme en el primer
   argumento) con add. ComputesInSteps.compose_polyTimeBound2:
   la cota compuesta t1 h0 len + 1 + t2 (h1 h0 len) (lb1 h0 len)
   es PolyTimeBound2 si t1, t2 y lb1 lo son (la uniformidad en
   h1 hace innecesario acotar h1).
2. Puente encodeSym <-> encode: encodeSym paso a separadores 0
   (sin ellos [[a, b]] y [[a], [b]] colapsan). litOfSym es el
   inverso parcial de litSym (litOfSym_litSym), decodeClauses
   parte por 0 y decodifica, y decodeClauses_encodeSym prueba la
   fidelidad; satisfiable_encodeSym_iff transfiere Satisfiable.
3. Corolario de pago condicional (CookLevinCapstone.lean):
   EncodeComputesGoal paso a forma universal en Msrc y Tbound;
   EncodeComputesGoal_imp_reduction: EncodeComputesGoal +
   NP_Language (via np_language_iff_sat / completitud + sonoridad)
   + decodeClauses_encodeSym da una reduccion determinista
   polinomica de L a SAT preservando pertenencia.

Verificacion: lake build EXIT 0 (8729 jobs); #print axioms de los
teoremas nuevos: [propext, Quot.sound] o
[propext, Classical.choice, Quot.sound]; sin sorry; diff de
Challenge = 0. Pendiente: subobjetivos 1-4 del capstone (cota de
literales, contadores de indices, exactlyOne, filtro hasTransitionB).

### Ronda 20: cota polinomica de literales totales (subobjetivo 1)

Nuevo CookLevinLiteralBound.lean: totalLiterals (suma de
longitudes de clausulas) acotada por familia
(stateClauses/headClauses/symClauses via exactlyOne_totalLiterals_le,
initial/accept/transition/frame/headContinuity via longitud de
clausula <= 1/1/6/5/2 por las cotas de longitud ya probadas) y
encode_totalLiterals_le global. encodeSym_length_eq descompone
encodeSym_length en totalLiterals + numero de clausulas, y
encodeSym_length_le_poly colapsa todo a
C * (input.length + 1) ^ (3 * (k + 1)) con T <= (input.length + 1) ^ k
y C explicita en los tamanos de M. Cierra el subobjetivo 1 del
capstone (la longitud de encodeSym es polinomica).

Verificacion: lake build EXIT 0 (8730 jobs); #print axioms de
exactlyOne_totalLiterals_le, encode_totalLiterals_le y
encodeSym_length_le_poly: [propext, Quot.sound]; sin sorry;
diff de Challenge = 0.

### Ronda 21: contadores unarios (subobjetivo 2)

Nuevo CookLevinCounters.lean: ComputesInSteps0 (partida y regreso
a cabezal 0, la forma que encaja con incrementReturnMachine) y
ComputesInSteps0.compose. Instancias: incrementReturnMachine
(replicate k 1 -> replicate (k+1) 1 en 2k+2 pasos) e
incrementManyMachine c (iteracion por composicion, tiempo
2*c*len + c*c + 2*c, con PolyTimeBoundC/PolyTimeBoundC de tiempo
y longitud de salida). Limite honesto: el dominio de
incrementManyMachine excluye el contador vacio (el traspaso de la
primera composicion exige cinta no vacia), y la multiplicacion por
un contador variable (t * S en stateVar) aun requiere una maquina
con bucle, no solo composicion fija.

Verificacion: lake build EXIT 0 (8731 jobs); axiomas
[propext, Classical.choice, Quot.sound] en las instancias de
composicion, [propext, Quot.sound] en la cota de tiempo; sin
sorry; diff de Challenge = 0.

### Ronda 22: descomposicion de exactlyOne y puente de hasTransitionB

Nuevo CookLevinExactlyOne.lean: exactlyOne = atLeastOne ++
atMostOne con cotas por parte (vars.length y
2 * vars.length^2), encodeClausesSym (encodeSym es un alias),
encodeClausesSym_length, exactlyOneSym_writeable (la escritura de
la codificacion ya esta cubierta por writeListMachine) y
hasTransitionB_iff_exists (puente booleano para el filtro).
Subobjetivos 3 y 4 aparcados con firma completa:
ExactlyOneMachineGoal y HasTransitionFilterGoal (ambos requieren
una maquina con bucle / multiplicacion por contador variable,
todavia no construida).

Verificacion: lake build EXIT 0 (8732 jobs); axiomas
[propext, Quot.sound] y [propext, Classical.choice, Quot.sound]
(writeable); sin sorry; diff de Challenge = 0.

### Ronda 23: decremento de contador unario

Nuevo CookLevinDecrement.lean: decrementReturnMachine (marca
1 -> 2, borra la ultima celda y desmarca volviendo), traza
explicita decrementReturnTrace en 2 * k + 2 pasos sobre
replicate k 1 (k ≥ 1), decrementReturn_acceptingTrace y
decrementReturnMachine_computesInSteps0 (replicate k 1 ->
replicate (k - 1) 1 ++ [0, 0], cabezal a 0). Prerrequisito de
la maquina con bucle: iterar un subprograma un numero variable
de veces consumiendo un contador.

Verificacion: lake build EXIT 0 (8733 jobs); axiomas
[propext, Classical.choice, Quot.sound]; sin sorry; diff de
Challenge = 0.

### Ronda 24: decremento desde un cabezal arbitrario

Nuevo CookLevinDecrementFrom.lean: decrementFromMachine
(estados 0-4; el retorno al origen no puede apoyarse en el
clamping de Nat en 0, asi que tras desmarcar hay una fase de
retorno y una fase final de aceptacion) y decrementFromTrace
sobre replicate n 1 partiendo de h0 (1 <= h0 < n), en
2 * (n - h0) + 3 pasos, con decrementFrom_trace_components en
forma reutilizable. Prerrequisito del bucle: decrementar el
contador situado despues de la zona de trabajo.

Verificacion: lake build EXIT 0 (8734 jobs); axiomas
[propext, Classical.choice, Quot.sound] / [propext, Quot.sound];
sin sorry; diff de Challenge = 0.

### Ronda 25: decremento sobre cinta arbitraria

Nuevo CookLevinDecrementGeneral.lean: decrementFromTraceGeneral
(bloque de unos en [h0, h0 + k), celda h0 + k nula, celda
h0 - 1 igual a 1) con decrementFromTraceGeneral_trace_components.
El sufijo se modela como decSuffix = updateTape (drop (h0+k)
input) 0 0: escribir 0 en la frontera reemplaza la cabeza del
sufijo, no inserta un blanco. Ultimo primitivo reusable antes
de la maquina de bucle.

Verificacion: lake build EXIT 0 (8735 jobs); axiomas
[propext, Classical.choice, Quot.sound] / [propext, Quot.sound];
sin sorry; diff de Challenge = 0.

### Ronda 26: la maquina de bucle

Nuevo CookLevinLoop.lean: loopMachine B w (estados de B ++
barrido derecho de w pasos ++ decremento embebido de
decrementFromMachine ++ chequeo ++ barrido izquierdo ++
aceptacion). loopMachine_valid (requiere 3 <= B.symbols.length)
y loopMachine_deterministic; especificacion LoopBody del
cuerpo. El chequeo lee la celda w tras el decremento: 1 ->
volver a B; 0 -> aceptar (con w = 0, directo a B.start).

Verificacion: lake build EXIT 0 (8736 jobs); axiomas
[propext, Classical.choice, Quot.sound] / [propext, Quot.sound];
sin sorry; diff de Challenge = 0.

### Ronda 27: lemas de pasos por fases

Lemas de fases en CookLevinLoop.lean: loopMachine_step_of_step
y loopMachine_step_of_accept (cuerpo), loopMachine_step_scanR
y scanR_end, loopMachine_step_scanL y scanL_end (barridos),
loopMachine_step_of_dec y loopMachine_step_dec_accept
(decremento embebido), loopMachine_step_check_one y
loopMachine_step_check_zero (chequeo). Correccion de diseno:
el barrido izquierdo final usa .Left (no .Stay) y el chequeo
con w = 0 vuelve directo a B.start.

Verificacion: lake build EXIT 0 (8736 jobs); sin sorry; diff
de Challenge = 0.

## 7. Límites que se mantienen

- Las equivalencias SAT/3-SAT, 3-SAT/CLIQUE y trazas/tableau son
  resultados semánticos en los modelos indicados; su lectura como
  afirmaciones sobre P/NP depende de las cotas de §3.
- `eth_imp_no_polyTime` / `eth_machine_imp_no_polyTime` no demuestran
  ETH ni su refutación.
- No se añadieron líneas exploratorias nuevas (paso 5 de `notes/10`):
  eso espera las propuestas del otro agente.
