# Estado del agente (rama de verificación)

> Actualizar en cada ronda. Rama: `agent/verificacion-hoja-de-ruta`.
> Objetivo: seguir `AGENTS.md` y `notes/10-hoja-de-ruta-verificacion.md`
> (pasos 1–4). No implementar líneas exploratorias nuevas sin revisar
> primero las propuestas del otro agente (literatura / líneas matemáticas).

## Trabajo actual

Pasos 1–4 de `notes/10`: build restaurado, modelos P/NP/ETH vinculados
a pasos de máquina, cotas de tamaño de Cook–Levin y representación
finita de CLIQUE. Ronda 2: colapso de `encode_length_le` a
`C * ((n+1)^(k+1))^3` y forma `∃ C K` (con corolario `NP_Language`)
en `CookLevinEfficiency.lean`. Ronda 3: modelo de trabajo estructural
(`CookLevinWork.lean`) para las 3 familias de `exactlyOne` con cota
polinómica, y cota superior `symVar_lt`. Ronda 4: trabajo de las 5
familias restantes (`initial`, `accept`, `transition`, `frame`,
`headContinuity`) con `Tm` explícito, `encodeWork_le` (forma suma) y
`encodeWork_le_pow` (colapso a `C * ((n+1)^(k+1))^3`). Ronda 5:
primer lema de simulación por máquina en
`CookLevinSimulation.lean` — máquina determinista y válida que
escanea la entrada (`scanRight_acceptingTrace`, `input.length + 1`
pasos) y su enlace con `flatMapWork` (`scanSteps_le_flatMapWork`).
Ronda 6: segundo primitivo, `appendMachine` (escribir un símbolo al
final de la cinta, con `append_acceptingTrace` en `input.length + 1`
pasos) y su corolario de contador unario (`increment_acceptingTrace` /
`increment_final_config`). Ronda 7: tercer primitivo,
`markMachine` (marcar celdas `1` como `2` al escanear, con
`mark_acceptingTrace` en `k + 1` pasos y los lemas de cinta sobre
`List.replicate`). Queda el retorno (desmarcar y volver al origen)
y `hasTransitionB` (ver Bloqueos). Ronda 8: cuarto primitivo,
`incrementReturnMachine` (marcar, incrementar y volver al origen
con `incrementReturn_acceptingTrace` en `2k + 2` pasos y
`incrementReturn_final_config`). Ronda 9: quinto primitivo,
`checkTransitionMachine` (verificar una entrada de transición en
4 pasos, con `checkTransition_acceptingTrace`) y el enlace
`hasTransitionB_of_mem`. Queda la composición de los primitivos en una máquina que
calcule `encode` (ver Bloqueos). Ronda 10: sonoridad del
verificador (`checkTransition_sound`: toda traza aceptante de
longitud `4` fuerza las cuatro lecturas). Ronda 11: composición
de máquinas (`composeMachine` / `composeMachine_acceptingTrace`:
secuenciar trazas aceptantes con un paso de handoff). Ronda 12:
primera composición de dos primitivos de principio a fin
(`incrementThenAppend_acceptingTrace`: incrementar y volver al
origen, luego añadir un símbolo; `3k + 5` pasos). Ronda 13:
`append` desde un cabezal arbitrario (`appendFrom_trace_components`)
y el primer doblado (`appendTwice_acceptingTrace`: anexar dos
veces sobre `List.replicate n 1`). Ronda 14: iteración general
`appendManyMachine` / `appendMany_acceptingTrace` (anexar `c`
veces por inducción con `composeMachine`; `appendManySteps`).
Ronda 15: primitiva de escritura de listas (`writeListMachine`
/ `writeListMachine_acceptingTrace`: escribir una lista de
literales sobre cinta en blanco en `xs.length + 1` pasos).

## Archivos que estoy modificando

- `formalization/Formalization/SolutionCookLevin.lean` — fix de
  `exactlyOne_length_le` (línea 641) + cotas de las 5 familias restantes
  y `encode_length_le`.
- `formalization/Formalization/MachineTimeDefs.lean` — **nuevo**:
  `Deterministic`, `InP`, `InNP_machine`, `InP_imp_InNP_machine`,
  `DecidesCNF_inTime`.
- `formalization/Formalization/EthDefs.lean` — `ETH_machine`,
  `ETHFalse_machine` (importa `MachineTimeDefs`).
- `formalization/Formalization/SolutionEth.lean` —
  `subexp_const_one`, `exists_classical_decider`, `not_ETH_abstract`,
  `eth_machine_iff_not_ethFalse_machine`, `eth_machine_imp_no_polyTime`.
- `formalization/Formalization/Definitions.lean` — solo aviso de
  fidelidad en la cabecera (sin cambiar enunciados).
- `formalization/Formalization/CliqueEfficiency.lean` — **nuevo**:
  `vertices`, `adjacentB`, `edges` y cotas.
- `formalization/Formalization/CookLevinEfficiency.lean` — **nuevo**
  (ronda 2): `encode_length_le_pow`, `encode_length_le_poly`,
  `encode_length_le_poly_of_NP_Language`.
- `formalization/Formalization/CookLevinWork.lean` — **nuevo**
  (ronda 3): modelo de trabajo `flatMapWork`/`exactlyOneWork`,
  cotas de las 3 familias de `exactlyOne` y cota polinómica.
  Ronda 4: `filterMapWork`, `transitionMainWork`, `frameClausesWork`,
  `headContinuityClausesWork`, `initialClausesWork`, `encodeWork`,
  `encodeWork_le` y `encodeWork_le_pow`.
- `formalization/Formalization/CookLevinSimulation.lean` — **nuevo**
  (ronda 5): `scanRightMachine` (determinista y válida), traza
  explícita `scanTrace`, `scanRight_acceptingTrace` y
  `scanSteps_le_flatMapWork`. Ronda 6: `appendMachine`,
  `append_acceptingTrace` y corolario de incremento unario. Ronda 7:
  `markMachine`, `mark_acceptingTrace` y lemas de `updateTape` sobre
  `List.replicate`. Ronda 8: `incrementReturnMachine`,
  `incrementReturn_acceptingTrace` y `incrementReturn_final_config`.
  Ronda 9: `checkTransitionMachine`, `checkTransition_acceptingTrace`
  y `hasTransitionB_of_mem`. Ronda 10: `checkTransition_sound` y
  los lemas `tapeAt_updateTape_tapeAt` / `checkTransitionMachine_trans_snd`.
  Ronda 11: `composeMachine`, `composeMachine_valid`,
  `composeMachine_deterministic` y `composeMachine_acceptingTrace`.
  Ronda 12: `incrementThenAppend_acceptingTrace` y
  `incrementThenAppend_final_config`. Ronda 13:
  `appendTraceFrom` / `appendFrom_trace_components` y
  `appendTwice_acceptingTrace`. Ronda 14: `appendManyMachine`,
  `appendMany_trace_components` y `appendMany_acceptingTrace`.
  Ronda 15: `writeListMachine`, `writeListTrace` y
  `writeListMachine_acceptingTrace`.
- `formalization/Formalization/SolutionCookLevin.lean` — `symVar_lt`
  (ronda 3).
- `formalization/Formalization.lean` — imports de los archivos nuevos.
- `notes/11-auditoria-modelos.md`, `notes/estado-agente.md`,
  `notes/07-registro-de-decisiones.md` — documentación.

## Resultados verificados

- `lake build` (desde `formalization/`, `PATH` con `~/.elan/bin`):
  **EXIT 0** (8727 jobs) tras la ronda 5.
- `exactlyOneFamiliesWork_le_pow` / `symVar_lt`: `#print axioms`
  solo `[propext, Quot.sound]`.
- `encodeWork_le` / `encodeWork_le_pow` / `transitionMainWork_le` /
  `frameClausesWork_le` / `headContinuityClausesWork_le` /
  `initialClausesWork_le`: `#print axioms` solo
  `[propext, Quot.sound]` (verificado con `lake env lean` en
  `Formalization/CheckAxioms.lean`, borrado tras la verificación).
- `scanRight_acceptingTrace` / `scanRightMachine_valid` /
  `scanRightMachine_deterministic` / `scanSteps_le_flatMapWork`:
  `#print axioms` solo `[propext, Classical.choice, Quot.sound]`
  (o subconjuntos), sin `sorryAx`.
- `append_acceptingTrace` / `appendMachine_valid` /
  `appendMachine_deterministic` / `increment_acceptingTrace` /
  `increment_final_config`: `#print axioms` estándar, sin `sorryAx`.
- `mark_acceptingTrace` / `markMachine_valid` /
  `markMachine_deterministic` / `updateTape_replicate_mark`:
  `#print axioms` estándar, sin `sorryAx`.
- `incrementReturn_acceptingTrace` / `incrementReturnMachine_valid` /
  `incrementReturnMachine_deterministic` / `incrementReturn_final_config`:
  `#print axioms` estándar, sin `sorryAx`.
- `checkTransition_acceptingTrace` / `checkTransitionMachine_valid` /
  `checkTransitionMachine_deterministic` / `hasTransitionB_of_mem`:
  `#print axioms` estándar, sin `sorryAx`.
- `checkTransition_sound`: `#print axioms` solo
  `[propext, Quot.sound]`.
- `composeMachine_acceptingTrace` / `composeMachine_valid` /
  `composeMachine_deterministic`: `#print axioms` estándar, sin
  `sorryAx`.
- `incrementThenAppend_acceptingTrace` /
  `incrementThenAppend_final_config`: `#print axioms` estándar,
  sin `sorryAx`.
- `appendTwice_acceptingTrace` / `appendFrom_trace_components`:
  `#print axioms` estándar, sin `sorryAx`.
- `appendMany_acceptingTrace` / `appendMany_trace_components` /
  `appendManyMachine_valid`: `#print axioms` estándar, sin
  `sorryAx`.
- `writeListMachine_acceptingTrace` / `writeListMachine_valid`:
  `#print axioms` estándar, sin `sorryAx`.
- `append_acceptingTrace` / `appendMachine_valid` /
  `appendMachine_deterministic` / `increment_acceptingTrace` /
  `increment_final_config`: `#print axioms` estándar, sin `sorryAx`.
- `encode_length_le_pow` / `encode_length_le_poly` /
  `encode_length_le_poly_of_NP_Language`: `#print axioms` solo
  `[propext, Quot.sound]`.
- `not_ETH_abstract` y `eth_machine_imp_no_polyTime`: `#print axioms`
  solo `[propext, Classical.choice, Quot.sound]` (verificado con
  `lake env lean Formalization/SolutionEth.lean`).
- Sin `sorry` en las soluciones nuevas/modificadas (grep).
- Enunciados de Challenge/Solution intactos: solo se añadieron
  definiciones/lemas nuevos y se corrigió una táctica en
  `exactlyOne_length_le`.
- Auditoría completa en `notes/11-auditoria-modelos.md`.

## Bloqueos y próximos pasos

- **Sin bloqueos de build.** Pendientes de la hoja de ruta:
  1. Simulación por máquina del modelo de trabajo: las 8 familias
     ya tienen cota polinómica (`encodeWork_le_pow`), y la ronda 5
     formalizó el primer eslabón (escaneo de la entrada con traza
     explícita y enlace con `flatMapWork`). Quedan los primitivos
     restantes: escribir en la cinta (append), recorrer con
     contadores (los índices `stateVar`/`headVar`/`symVar`) y
     `hasTransitionB`; sin ellos no se afirma que `encode` sea
     computable por `Machine` en tiempo polinómico. `Tm` es
     hipótesis explícita porque `Machine.Valid` no acota
     `(M.trans q s).length`. No rellenar el hueco con una función
     de coste abstracta: repetiría el defecto de vacuidad de `InNP`.
  2. Paso 5 de `notes/10` (investigación acotada desde
     `SolutionDecisionTree.lean`): **esperar propuestas del otro agente**.
- Verificar con el segundo kernel (`comparator-check.sh` / nanoda)
  cuando la rama esté lista para PR; en esta ronda solo se corrió
  `lake build`.

## Actualizacion ronda 16

- Trabajo actual: CookLevinSimulation.lean (2328 lineas). Se
  generalizo writeListMachine a cinta inicial arbitraria
  (writeListTraceOn, writeListOn_acceptingTrace) y se compuso
  dos escrituras consecutivas (writeListConcat_acceptingTrace,
  cinta final xs ++ ys ++ [0]).
- Resultados verificados: lake build EXIT 0 (8727 jobs); axiomas
  estandar en los teoremas nuevos; sin sorry fuera de Challenge;
  enunciados de Challenge intactos.
- Bloqueos: ninguno de build. Proximos pasos: contadores de indices
  (stateVar/headVar/symVar) y hasTransitionB para la maquina
  que calcule encode completo. El paso 5 de notes/10 sigue
  esperando propuestas del otro agente.

## Actualizacion ronda 17

- Trabajo actual: nuevo CookLevinAlgebra.lean (409 lineas). Se
  fijo la interfaz ComputesInSteps y se probaron su composicion
  (ComputesInSteps.compose) e instancias para writeListMachine y
  appendMachine, mas la demo writeListConcat_computesInSteps.
- Resultados verificados: lake build EXIT 0 (8728 jobs); axiomas
  estandar; sin sorry en el archivo nuevo; enunciados de Challenge
  intactos. Re-scope: el Challenge solo exige completitud; el
  capstone de computabilidad de encode es existencial y se ataca
  por algebra de composicion.
- Bloqueos: ninguno de build. Proximos pasos: codificacion de
  Lit (par variable, signo) a simbolos de cinta para enunciar
  ComputesInSteps sobre encode; instanciar scanRightMachine y
  checkTransitionMachine (este como decisor, no como funcion).

## Actualizacion ronda 18

- Trabajo actual: CookLevinAlgebra.lean (litSym, encodeSym,
  scanRightMachine_computesInSteps, checkTransition_decides) y
  nuevo CookLevinCapstone.lean con EncodeComputesGoal parqueado.
- Resultados verificados: lake build EXIT 0 (8729 jobs); axiomas
  estandar; sin sorry en los archivos nuevos; enunciados de
  Challenge intactos.
- Bloqueos: ninguno de build. Proximos pasos: cota del numero
  total de literales de encode (encodeSym_length la reduce a suma
  de longitudes de clausulas) y contadores de indices
  stateVar/headVar/symVar. El paso 5 de notes/10 sigue esperando
  propuestas del otro agente.

## Actualizacion ronda 19

- Trabajo actual: algebra PolyTimeBoundC/PolyTimeBound2 en
  MachineTimeDefs.lean; compose_polyTimeBound2 y puente
  encodeSym <-> encode (separadores 0, decodeClauses) en
  CookLevinAlgebra.lean; EncodeComputesGoal universal y
  EncodeComputesGoal_imp_reduction en CookLevinCapstone.lean.
- Resultados verificados: lake build EXIT 0 (8729 jobs); axiomas
  estandar; sin sorry; enunciados de Challenge intactos.
- Bloqueos: ninguno de build. Proximos pasos (subobjetivos del
  capstone): (1) cota del numero total de literales de encode,
  (2) contadores de indices stateVar/headVar/symVar, (3)
  generacion de exactlyOne, (4) filtro hasTransitionB, (5)
  composicion de las 8 familias.

## Actualizacion ronda 20

- Trabajo actual: CookLevinLiteralBound.lean (nuevo). Subobjetivo
  1 del capstone cerrado: encodeSym_length_le_poly.
- Resultados verificados: lake build EXIT 0 (8730 jobs); axiomas
  [propext, Quot.sound]; sin sorry; enunciados de Challenge
  intactos.
- Bloqueos: ninguno de build. Proximos pasos: (2) contadores de
  indices stateVar/headVar/symVar como maquinas, (3) generacion
  de exactlyOne, (4) filtro hasTransitionB.

## Actualizacion ronda 21

- Trabajo actual: CookLevinCounters.lean (nuevo). Subobjetivo
  2 cerrado en su alcance de composicion fija: contadores unarios
  incrementales con ComputesInSteps0 y cotas polinomicas.
- Resultados verificados: lake build EXIT 0 (8731 jobs); axiomas
  [propext, Classical.choice, Quot.sound]; sin sorry; enunciados
  de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: multiplicar por contador
  variable (bucle) para stateVar/headVar/symVar; (3) generacion
  de exactlyOne; (4) filtro hasTransitionB.

## Actualizacion ronda 22

- Trabajo actual: CookLevinExactlyOne.lean (nuevo). Descomposicion
  y cotas de exactlyOne, encodeClausesSym, escritura cubierta por
  writeListMachine, puente de hasTransitionB.
- Resultados verificados: lake build EXIT 0 (8732 jobs); axiomas
  [propext, Quot.sound] / [propext, Classical.choice, Quot.sound];
  sin sorry; enunciados de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: maquina con bucle
  (decremento + iteracion) para ExactlyOneMachineGoal y
  HasTransitionFilterGoal; multiplicacion por contador variable
  para stateVar/headVar/symVar.

## Actualizacion ronda 23

- Trabajo actual: CookLevinDecrement.lean (nuevo). Decremento
  de contador unario con traza explicita y ComputesInSteps0.
- Resultados verificados: lake build EXIT 0 (8733 jobs); axiomas
  [propext, Classical.choice, Quot.sound]; sin sorry; enunciados
  de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: maquina de bucle que
  itere un subprograma variablemente usando el decremento (para
  desparcar ExactlyOneMachineGoal y HasTransitionFilterGoal) y
  multiplicacion por contador variable.

## Actualizacion ronda 24

- Trabajo actual: CookLevinDecrementFrom.lean (nuevo). Decremento
  de bloque unario desde h0 >= 1 con traza en componentes.
- Resultados verificados: lake build EXIT 0 (8734 jobs); axiomas
  [propext, Classical.choice, Quot.sound]; sin sorry; enunciados
  de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: maquina de bucle que
  itere un subprograma variablemente (componer body + prueba y
  decremento del contador) para desparcar
  ExactlyOneMachineGoal y HasTransitionFilterGoal.

## Actualizacion ronda 25

- Trabajo actual: CookLevinDecrementGeneral.lean (nuevo).
  Decremento de bloque unario en [h0, h0+k) sobre cinta
  arbitraria, con componentes de traza.
- Resultados verificados: lake build EXIT 0 (8735 jobs); axiomas
  [propext, Classical.choice, Quot.sound]; sin sorry; enunciados
  de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: maquina de bucle
  (composicion de cuerpo + decremento por induccion) para
  desparcar ExactlyOneMachineGoal y HasTransitionFilterGoal.

## Actualizacion ronda 26

- Trabajo actual: CookLevinLoop.lean (nuevo). loopMachine B w
  con Valid y Deterministic; especificacion LoopBody.
- Resultados verificados: lake build EXIT 0 (8736 jobs); axiomas
  [propext, Classical.choice, Quot.sound]; sin sorry; enunciados
  de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: lemas de pasos por
  fases (cuerpo, barrido, decremento, chequeo) e induccion
  sobre k para desparcar ExactlyOneMachineGoal y
  HasTransitionFilterGoal.

## Actualizacion ronda 27

- Trabajo actual: CookLevinLoop.lean. Lemas de pasos por
  fases (cuerpo, barridos, decremento, chequeo) verdes.
- Resultados verificados: lake build EXIT 0 (8736 jobs); sin
  sorry; enunciados de Challenge intactos.
- Bloqueos: ninguno de build. Pendiente: traza de una
  iteracion y su propiedad de paso; induccion sobre k para
  desparcar ExactlyOneMachineGoal y HasTransitionFilterGoal.
