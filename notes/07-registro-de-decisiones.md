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

## Refutaciones y callejones sin salida

*(Vacío al inicio. Se añadirá cada vez que una idea sea descartada.)*
