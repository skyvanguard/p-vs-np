# 07 — Registro de decisiones e hipótesis de trabajo

Reglas: toda idea entra aquí con estado y fecha. Los callejones sin
salida se conservan (son el control negativo del proyecto).

## Decisiones tomadas (Fase 0)

| # | Decisión | Motivo |
|---|---|---|
| D1 | Enfoque fundacional primero, ideas nuevas después. | Sin definiciones y barreras, cualquier intento es indemostrable. |
| D2 | Etiquetado estricto `[TEOREMA]` / `[CONJETURA]` / `[ABIERTO]` / `[HEURÍSTICA]` / `[BARRIERA]`. | Evitar que intuiciones se promuevan a hechos. |
| D3 | Laboratorio SAT/DPLL como generador de intuición, nunca como prueba. | Los datos de tamaños pequeños no extrapolan a lo asintótico. |
| D4 | Hipótesis de trabajo: `P ≠ NP` es la conjetura más plausible. | Evidencia informal (§6 de `notes/05`); **no** es teorema. |
| D5 | Adoptar el otoño 2026 como Fase 0.5: ETH falsa y VP ≠ VNP son claims formalizados en examen, **no** resolución de P vs NP. | Verificación en fuentes primarias (`notes/08`); README de Anthropic: "This does not settle P vs NP". |
| D6 | La ruta de formalización copiará el esquema Challenge/Solution + segundo kernel de `anthropics/formal-math`, no solo "usar Lean". | Es el mecanismo que hizo auditables los claims de 2026. |

## Hipótesis de trabajo

- H1 `[CONJETURA]`: `P ≠ NP`.
- H2 `[CONJETURA]`: `NP ≠ coNP` y PH no colapsa.
- H3 `[HEURÍSTICA]`: el escalado experimental de DPLL sobre 3-SAT
  aleatorio mostrará la región de transición de fase esperada
  (densidad `m/n ≈ 4.26`). Se contrastará en la Fase 4 con
  `experiments/`; si no aparece, se registrará la refutación aquí.

## Ideas / intentos

*(Vacío al inicio. Cada entrada: fecha, idea, estado, resultado.)*

1. **2026-12-20 — Inicio.** Sin ideas de prueba; el objetivo es la base.
   Estado: `en curso (Fase 0–1)`.
2. **2026-12-20 — Ronda 1 del objetivo autónomo.** Demostrada en Lean
   (segundo kernel nanoda: PASS) la reducción SAT → 3-SAT
   (`sat_iff_3cnf`): cualquier fórmula es satisfacible si y solo si
   su reducción por cadenas es satisfacible y 3-CNF. Es una pieza de
   NP-completitud, **no** una resolución ni una refutación de P vs NP.
   Estado: `demostrada (formalizada)`.
3. **2026-12-20 — Ronda 2 del objetivo autónomo.** Demostrada en Lean
   (nanoda PASS) la reducción 3-SAT → CLIQUE (`sat_iff_clique`).
   Segunda escalera de NP-completitud verificada por doble kernel.
   No decide P vs NP. Estado: `demostrada (formalizada)`.
4. **2026-12-20 — Ronda 3 del objetivo autónomo.** Formalizada la ETH
   con Mathlib y verificada por nanoda (`eth_imp_no_polyTime`: ETH ⇒
   no hay decider polinómico de 3-SAT; `polyTime_imp_subexp`). Es una
   formalización del enunciado, no una prueba de ETH ni de su
   refutación. Estado: `demostrada (formalizada)`.
5. **2026-12-20 — Ronda 4 del objetivo autónomo.** Demostrada en Lean
   (nanoda PASS) la completitud de Cook–Levin: traza aceptante ⇒
   `encode` satisfactoria. La sonoridad (asignación ⇒ traza) queda
   pendiente. No decide P vs NP. Estado: `demostrada (formalizada)`.
6. **2026-12-20 — Ronda 5 del objetivo autónomo.** Demostrada en Lean
   (nanoda PASS) la sonoridad de Cook–Levin y el `↔` completo, más el
   corolario NP ⊆ SAT (`np_language_iff_sat`). La cadena NP-completa
   está formalizada de punta a punta en este modelo. No decide P vs NP.
   Estado: `demostrada (formalizada)`.
7. **2026-12-20 — Ronda 6 del objetivo autónomo.** Primera cota
   inferior formalizada y verificada por nanoda: profundidad de
   árboles de decisión para PARITY ≥ número de variables
   (`depth_ge_length_of_parity`). Modelo restringido, no decide
   P vs NP. Estado: `demostrada (formalizada)`.
8. **2026-12-20 — Fase 0.5 cerrada.** Definiciones de ETH/VP-VNP en `notes/09`;
   Lean 4.37.1 instalado (elan 4.5.0); proyecto `formalization/` compila desde limpio
   y prueba P ⊆ NP por verificadores sin axiomas. Estado: `hecho`.

9. **2026-12-21 — Revisión de continuidad.** `lake build` falló en
   `SolutionCookLevin.lean:641`. Se identificó que `Decides` y `Subexp`
   no vinculan el tiempo al decisor y quedan obligaciones de eficiencia en
   las reducciones. Estado: `pendiente`. Ver `notes/10-hoja-de-ruta-verificacion.md`.

10. **2026-12-21 — Verificación (rama `agent/verificacion-hoja-de-ruta`).**
    `lake build` restaurado: el primer término de `exactlyOne` es una lista
    singleton, no un `map` desnudo. Auditoría de modelos en
    `notes/11-auditoria-modelos.md`: la ETH abstracta es refutable tal como
    estaba formalizada (`not_ETH_abstract`: `τ ≡ 1` con un decisor clásico);
    se añadió `MachineTimeDefs` (`InP`/`InNP_machine`/`DecidesCNF_inTime`,
    tiempos = pasos `Step`) y `ETH_machine` con su implicación a no-polino-
    mico. Eficiencia: cotas de las 5 familias restantes de `encode` y
    `encode_length_le`; CLIQUE con representación finita explícita
    (`CliqueEfficiency`: `|vertices| = 3m`, `|edges| ≤ (3m)²`). Pendiente:
    colapsar `encode_length_le` a una única potencia en `n` y tiempo de
    construcción de `encode`. Verificación: `lake build` EXIT 0, axiomas
    estándar. No decide P vs NP ni la ETH matemática. Estado: `en curso`.

11. **2026-12-21 — Colapso polinómico de `encode` (ronda 2).** En
    `CookLevinEfficiency.lean`: `encode_length_le_pow` (si `T ≤ (n+1)^k`,
    longitud de `encode` ≤ `C * ((n+1)^(k+1))^3` con `C` explícita en
    los tamaños de la máquina), `encode_length_le_poly` (forma `∃ C K`)
    y corolario para `NP_Language`. Axiomas: solo `[propext, Quot.sound]`;
    `lake build` EXIT 0 (8725 jobs). Pendiente: tiempo polinómico de
    construcción de `encode` (hoy solo tamaño). Estado: `en curso`.

12. **2026-12-21 — Modelo de trabajo de `exactlyOne` (ronda 3).** En
    `CookLevinWork.lean`: coste estructural definido por las operaciones
    de lista (`flatMapWork`/`exactlyOneWork`), cotas de las 3 familias de
    `exactlyOne` y `exactlyOneFamiliesWork_le_pow` (trabajo ≤ `C * ((n+1)^(k+1))^3`); más `symVar_lt`.
    Axiomas: solo `[propext, Quot.sound]`; `lake build` EXIT 0 (8726 jobs).
    Pendiente: trabajo de las 5 familias restantes y simulación por máquina.
    Estado: `en curso`.

13. **2026-12-21 — Trabajo de las 5 familias restantes (ronda 4).** En
    `CookLevinWork.lean`: `initialClausesWork_le`, `transitionMainWork_le`
    (absorciones 8…256 → 1024; `Tm` explícito para `hasTransitionB`),
    `frameClausesWork_le` (224), `headContinuityClausesWork_le` (512),
    `encodeWork_le` (forma suma) y `encodeWork_le_pow` (colapso a
    `C * ((n+1)^(k+1))^3`). Axiomas: solo `[propext, Quot.sound]`;
    `lake build` EXIT 0 (8726 jobs). Pendiente: simulación por máquina
    del modelo de trabajo. Estado: `en curso`.

14. **2026-12-21 — Primer lema de simulación por máquina (ronda 5).** En
    `CookLevinSimulation.lean`: `scanRightMachine` (determinista y
    válida), traza explícita `scanTrace`, `scanRight_acceptingTrace`
    (`input.length + 1` pasos) y `scanSteps_le_flatMapWork` (enlace
    con el modelo de trabajo). Axiomas estándar, sin `sorryAx`;
    `lake build` EXIT 0 (8727 jobs). Pendiente: primitivos de
    escritura, contadores de índices y `hasTransitionB` para simular
    `encode` completo. Estado: `en curso`.

15. **2026-12-21 — Primitivo append y contador unario (ronda 6).** En
    `CookLevinSimulation.lean`: `appendMachine`/`append_acceptingTrace`
    (escribir un símbolo al final en `input.length + 1` pasos) y
    corolario de incremento unario (`increment_acceptingTrace`,
    `increment_final_config`). Axiomas estándar, sin `sorryAx`;
    `lake build` EXIT 0 (8727 jobs). Pendiente: contadores de índices
    y `hasTransitionB` para simular `encode` completo. Estado:
    `en curso`.

16. **2026-12-21 — Primitivo mark (ronda 7).** En
    `CookLevinSimulation.lean`: `markMachine`/`mark_acceptingTrace`
    (marcar celdas `1` como `2` en `k + 1` pasos) y lemas de cinta
    sobre `List.replicate`. Axiomas estándar, sin `sorryAx`;
    `lake build` EXIT 0 (8727 jobs). Pendiente: retorno con
    desmarcado y `hasTransitionB`. Estado: `en curso`.

17. **2026-12-21 — Incremento con retorno (ronda 8).** En
    `CookLevinSimulation.lean`: `incrementReturnMachine` /
    `incrementReturn_acceptingTrace` (`2k + 2` pasos, cabezal de
    vuelta en `0`) e `incrementReturn_final_config`. Axiomas
    estándar, sin `sorryAx`; `lake build` EXIT 0 (8727 jobs).
    Pendiente: simulación de `hasTransitionB`. Estado: `en curso`.

18. **2026-12-21 — Verificador de una entrada de transición (ronda 9).**
    En `CookLevinSimulation.lean`: `checkTransitionMachine` /
    `checkTransition_acceptingTrace` (4 pasos) y
    `hasTransitionB_of_mem`. Axiomas estándar, sin `sorryAx`;
    `lake build` EXIT 0 (8727 jobs). Pendiente: sonoridad del
    verificador y composición de primitivos en una máquina que
    calcule `encode`. Estado: `en curso`.

19. **2026-12-21 — Sonoridad del verificador (ronda 10).** En
    `CookLevinSimulation.lean`: `checkTransition_sound` (toda traza
    aceptante de longitud `4` fuerza las cuatro lecturas) con los
    lemas `tapeAt_updateTape_tapeAt` y
    `checkTransitionMachine_trans_snd`. Axiomas `[propext,
    Quot.sound]`; `lake build` EXIT 0 (8727 jobs). Pendiente:
    composición de primitivos en una máquina que calcule `encode`.
    Estado: `en curso`.

20. **2026-12-21 — Composición de máquinas (ronda 11).** En
    `CookLevinSimulation.lean`: `composeMachine` /
    `composeMachine_acceptingTrace` (secuenciar trazas aceptantes
    con un paso de handoff, `T1 + 1 + T2` pasos). Axiomas
    estándar, sin `sorryAx`; `lake build` EXIT 0 (8727 jobs).
    Pendiente: construir una máquina que calcule `encode` a partir
    de los primitivos. Estado: `en curso`.

21. **2026-12-21 — Primera composición de primitivos (ronda 12).**
    En `CookLevinSimulation.lean`:
    `incrementThenAppend_acceptingTrace` (`3k + 5` pasos) e
    `incrementThenAppend_final_config`. Axiomas estándar, sin
    `sorryAx`; `lake build` EXIT 0 (8727 jobs). Pendiente: máquina
    que calcule `encode` completo. Estado: `en curso`.

22. **2026-12-21 — Anexar desde un cabezal arbitrario y doblado
    (ronda 13).** En `CookLevinSimulation.lean`:
    `appendFrom_trace_components` y `appendTwice_acceptingTrace`.
    Axiomas estándar, sin `sorryAx`; `lake build` EXIT 0 (8727
    jobs). Pendiente: iteración general de `composeMachine` y la
    máquina que calcule `encode` completo. Estado: `en curso`.

23. **2026-12-21 — Iteración general de `composeMachine` (ronda
    14).** En `CookLevinSimulation.lean`: `appendManyMachine` /
    `appendMany_acceptingTrace` (anexar `c` veces por inducción;
    `appendManySteps`, `appendManyFinalHead`). Axiomas estándar,
    sin `sorryAx`; `lake build` EXIT 0 (8727 jobs). Pendiente: la
    máquina que calcule `encode` completo (contadores de índices
    y escritura de cláusulas). Estado: `en curso`.

24. **2026-12-21 — Primitiva de escritura de listas (ronda 15).**
    En `CookLevinSimulation.lean`: `writeListMachine` /
    `writeListMachine_acceptingTrace` (escribir una lista sobre
    cinta en blanco en `xs.length + 1` pasos). Axiomas estándar,
    sin `sorryAx`; `lake build` EXIT 0 (8727 jobs). Pendiente: la
    máquina que calcule `encode` completo. Estado: `en curso`.

25. **2026-12-21 — Escritura sobre cinta arbitraria y composicion
    de escrituras (ronda 16).** En CookLevinSimulation.lean:
    writeListTraceOn / writeListOn_acceptingTrace (escribir una
    lista desde cualquier cinta inicial y cabezal) y
    writeListConcat_acceptingTrace / writeListConcat_final_config
    (composicion de dos escrituras: cinta final xs ++ ys ++ [0]).
    Axiomas estandar, sin sorryAx; lake build EXIT 0 (8727
    jobs). Pendiente: contadores de indices y hasTransitionB para
    la maquina que calcule encode completo. Estado: en curso.

26. **2026-12-21 — Capa de algebra ComputesInSteps (ronda 17).**
    Nuevo archivo CookLevinAlgebra.lean: interfaz ComputesInSteps
    (desde cabezal arbitrario, con dominio P y longitud exacta lb),
    composeMachine_trace_components y ComputesInSteps.compose
    (composicion de f/h/lb y suma de cotas). Instancias:
    writeListMachine_computesInSteps y appendMachine_computesInSteps,
    y demo writeListConcat_computesInSteps. Re-scope registrado:
    el Challenge solo exige completitud; el objetivo de computabilidad
    de encode es existencial (existe M, t), no la maquina monolito.
    Axiomas estandar, sin sorryAx; lake build EXIT 0 (8728 jobs).
    Pendiente: codificacion de Lit a simbolos y capstone sobre encode.
    Estado: en curso.

27. **2026-12-21 — Codificacion de literales, scan y capstone
    parqueado (ronda 18).** En CookLevinAlgebra.lean: litSym /
    litSym_inj / encodeSym / encodeSym_length; instancia
    scanRightMachine_computesInSteps (scanTraceFrom); decisor
    checkTransition_decides. Nuevo CookLevinCapstone.lean con el
    objetivo parqueado EncodeComputesGoal (existe Menc determinista
    con ComputesInSteps sobre encodeSym y cotas PolyTimeBound) y
    corolario condicional; subobjetivos pendientes: (1) cota del
    numero total de literales, (2) contadores de indices,
    (3) generacion de exactlyOne, (4) filtro hasTransitionB,
    (5) composicion de las 8 familias. Axiomas estandar, sin
    sorryAx; lake build EXIT 0 (8729 jobs). Estado: en curso.

28. **2026-12-21 — Algebra PolyTimeBound, puente encodeSym y
    corolario de pago (ronda 19).** MachineTimeDefs.lean:
    PolyTimeBoundC/PolyTimeBound2 y lemas add/mul/comp/const_mul/
    mono. CookLevinAlgebra.lean: ComputesInSteps.compose_polyTimeBound2;
    encodeSym con separadores 0, litOfSym, decodeClauses y
    decodeClauses_encodeSym (fidelidad encodeSym <-> encode) +
    satisfiable_encodeSym_iff. CookLevinCapstone.lean:
    EncodeComputesGoal en forma universal y corolario condicional
    EncodeComputesGoal_imp_reduction (reduccion determinista
    polinomica NP -> SAT). Axiomas estandar, sin sorryAx; lake
    build EXIT 0 (8729 jobs). Estado: en curso.

29. **2026-12-21 — Cota polinomica de literales totales (ronda 20,
    subobjetivo 1 del capstone).** Nuevo CookLevinLiteralBound.lean:
    totalLiterals por familia y encode_totalLiterals_le;
    encodeSym_length_le_poly: si T <= (n + 1) ^ k, la longitud de
    encodeSym es <= C * (n + 1) ^ (3 * (k + 1)) con C explicita en
    los tamanos de M. Axiomas [propext, Quot.sound], sin sorryAx;
    lake build EXIT 0 (8730 jobs). Pendiente: contadores de
    indices, generacion de exactlyOne, filtro hasTransitionB.
    Estado: en curso.

30. **2026-12-21 — Contadores unarios (ronda 21, subobjetivo 2).**
    Nuevo CookLevinCounters.lean: ComputesInSteps0 y su compose;
    incrementReturnMachine e incrementManyMachine c como
    ComputesInSteps0 con cotas polinomicas explicitas. Multiplicar
    por un contador variable (t * S) queda como bucle pendiente.
    Axiomas [propext, Classical.choice, Quot.sound] (composicion)
    y [propext, Quot.sound] (cota de tiempo); lake build EXIT 0
    (8731 jobs). Estado: en curso.

31. **2026-12-21 — Descomposicion de exactlyOne y puente de
    hasTransitionB (ronda 22, subobjetivos 3-4).** Nuevo
    CookLevinExactlyOne.lean con descomposicion y cotas por parte,
    encodeClausesSym, exactlyOneSym_writeable y
    hasTransitionB_iff_exists. ExactlyOneMachineGoal y
    HasTransitionFilterGoal aparcados con firma completa: ambos
    requieren maquina con bucle. Axiomas [propext, Quot.sound] /
    [propext, Classical.choice, Quot.sound]; lake build EXIT 0
    (8732 jobs). Estado: en curso.

32. **2026-12-21 — Decremento de contador unario (ronda 23).**
    Nuevo CookLevinDecrement.lean: decrementReturnMachine,
    decrementReturn_acceptingTrace y
    decrementReturnMachine_computesInSteps0. Prerrequisito del
    bucle (iterar un numero variable de veces). Axiomas
    [propext, Classical.choice, Quot.sound]; lake build EXIT 0
    (8733 jobs). Estado: en curso.

33. **2026-12-21 — Decremento desde cabezal arbitrario (ronda 24).**
    Nuevo CookLevinDecrementFrom.lean: decrementFromMachine y
    decrementFrom_trace_components. Prerrequisito del bucle.
    Axiomas [propext, Classical.choice, Quot.sound] /
    [propext, Quot.sound]; lake build EXIT 0 (8734 jobs).
    Estado: en curso.

34. **2026-12-22 — Decremento sobre cinta arbitraria (ronda 25).**
    Nuevo CookLevinDecrementGeneral.lean. Prerrequisito del
    bucle. Axiomas [propext, Classical.choice, Quot.sound] /
    [propext, Quot.sound]; lake build EXIT 0 (8735 jobs).
    Estado: en curso.

35. **2026-12-22 — Maquina de bucle (ronda 26).**
    Nuevo CookLevinLoop.lean: loopMachine, Valid, Deterministic,
    LoopBody. Axiomas [propext, Classical.choice, Quot.sound] /
    [propext, Quot.sound]; lake build EXIT 0 (8736 jobs).
    Estado: en curso.

36. **2026-12-22 — Pasos por fases del bucle (ronda 27).**
    Lemas de fases en CookLevinLoop.lean. lake build EXIT 0
    (8736 jobs); sin sorry. Estado: en curso.

## Refutaciones y callejones sin salida

*(Vacío al inicio. Se añadirá cada vez que una idea sea descartada.)*
