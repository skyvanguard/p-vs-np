# Investigación 03 — Qué permitiría una mejora de 3-SAT

## Puente documentado

[TEOREMA, condicional] Williams, en el teorema 5.8 de su encuesta, demuestra que si 3-SAT se decide en tiempo 2^{εn} para todo ε > 0, existe un lenguaje en TIME[2^{O(n)}]^NP que, para todo c ≥ 1, no tiene circuitos de tamaño cn. Aquí n mide variables en la hipótesis de SAT y bits de entrada en la conclusión.

La fuente de 2026 de Anthropic presenta una máquina de Turing con tiempo subexponencial para 3-SAT. Su enunciado formal especifica una codificación, cláusulas sin duplicados y condiciones sobre las variables. La aplicación del teorema de Williams exige revisar la correspondencia de esas convenciones con las suyas. No se ha ejecutado aquí la formalización externa ni realizado una auditoría humana completa.

## Verificaciones antes de reutilizarlo

1. Comparar el orden de cuantificadores. La hipótesis de Williams permite un algoritmo distinto para cada ε. Una máquina con una cota 2^{o(n)} uniforme sería suficiente bajo una codificación compatible.
2. Verificar cómo se eliminan duplicados y cómo se numeran variables. Para anchura fija hay un número polinómico de cláusulas distintas. El costo de leer y normalizar entradas arbitrarias debe contabilizarse según su longitud real.
3. Registrar por separado el resultado publicado, la correspondencia de modelos y la prueba de cualquier corolario propio. Una prueba Lean del enunciado externo no establece automáticamente la traducción al modelo local.

## Alcance

El lenguaje de la conclusión pertenece a una clase con tiempo exponencial y oráculo NP. Una cota contra tamaños lineales en esa clase no da una cota superpolinómica para un lenguaje de NP. El resultado tampoco proporciona una cota inferior para el tiempo de un algoritmo SAT general. No se deduce P ≠ NP.

El teorema sí ofrece una pregunta de investigación concreta. ¿Qué hipótesis adicionales de la demostración permitirían reducir la clase de la conclusión o reforzar el tamaño de la cota? Antes de ensayar una respuesta conviene estudiar la simulación y sus costos, especialmente la construcción de circuitos y el acceso al oráculo.

## Fuentes

- R. Williams, [Algorithms for Circuits and Circuits for Algorithms](https://people.csail.mit.edu/rrw/ICM-survey.pdf), sección 5.2, teorema 5.8.
- Anthropic, [enunciados Lean de ETH](https://github.com/anthropics/formal-math/blob/main/eth/MainResults.lean), definiciones `IsKCNF`, `DecidesKSat`, `ETH` y `MainTheorem`.
- Anthropic, [descripción de la formalización](https://github.com/anthropics/formal-math/tree/main/eth).
