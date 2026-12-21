# 10 — Hoja de ruta de verificación

## Punto de partida

La revisión local del 21 de diciembre de 2026 encontró que `lake build` falla en `formalization/Formalization/SolutionCookLevin.lean:641`. El `rw` sobre `List.length_map` no encuentra el patrón tras desplegar `exactlyOne`. La caché de Mathlib se descargó correctamente. No se repitió la comprobación con `nanoda`.

Las equivalencias SAT/3-SAT, 3-SAT/CLIQUE y trazas/tableau son trabajo útil. Su alcance depende de los modelos definidos. En `EthDefs.lean`, `Decides M` y `Subexp τ` son independientes. Una función constante `τ` satisface `Subexp` sin medir la ejecución de `M`. La prueba lógica existente no establece una cota temporal para un algoritmo. En `Definitions.lean`, el verificador tampoco tiene una condición de ejecución polinómica.

## Orden de trabajo

1. **Restaurar la compilación.** Revisar `exactlyOne_length_le` alrededor de la línea 641. Simplificar la longitud de la lista singleton y de `flatMap` con los lemas apropiados. Ejecutar `lake build` desde `formalization/` y resolver los errores restantes. Conservar los enunciados de los desafíos.
2. **Revisar los modelos.** Documentar qué representa cada máquina, cómo se codifican entradas y qué cuenta como paso. Vincular la cota temporal a ejecuciones de una máquina efectiva. Añadir ejemplos que impidan atribuir tiempo constante a un decisor arbitrario. Distinguir los lemas abstractos existentes de afirmaciones sobre P, NP y ETH.
3. **Completar la reducción.** En Cook–Levin, separar la equivalencia semántica ya enunciada de las obligaciones de tamaño y computabilidad polinómicos. Probar una cota del tamaño de `encode` y justificar el algoritmo de construcción en función de la longitud de entrada y del tiempo simulado. Revisar también la representación finita del grafo para CLIQUE.
4. **Reformular ETH.** Usar el modelo de ejecución revisado y precisar la medida de tamaño y los cuantificadores. Mantener explícito que `eth_imp_no_polyTime` por sí solo no demuestra ETH ni su refutación.
5. **Elegir una investigación acotada.** Partir de `SolutionDecisionTree.lean`. Comparar posibles extensiones de cotas para modelos restringidos y documentar su relación con P vs NP. Formular un objetivo falsable antes de añadir pruebas.

## Verificación y entrega

Desde `formalization/`, ejecutar `lake exe cache get` si falta la caché y después `lake build`. Para las comprobaciones independientes, consultar `README.md` y los scripts de `formalization/.github/`. Registrar los comandos, resultados y limitaciones en `notes/07-registro-de-decisiones.md`.

Actualizar las notas cuando cambie el significado de un enunciado. Mantener separados los resultados comprobados, las hipótesis y los experimentos. Ninguno de los resultados locales descritos resuelve P vs NP.
