# Investigación 11 — Umbrales y consultas formalizados

## Resultado

Se formalizaron dos modelos en Lean 4 sin Mathlib. [ThresholdCircuit](ThresholdCircuit.lean) representa circuitos mediante secuencias de puertas sobre conjuntos de funciones booleanas. Cada paso conserva las funciones anteriores, lo que permite compartir resultados. [ThresholdFormula](ThresholdFormula.lean) usa árboles de sintaxis con tamaño igual al número de puertas internas.

En el modelo de circuitos, `intermediate` demuestra que, si una función obtenida mediante una secuencia no tiene tamaño a lo sumo `s`, existe una función de tamaño entre `s+1` y `2*s+1`. El tamaño se mide respecto al conjunto inicial de funciones disponibles. El argumento recompone las dos entradas de una puerta. `two_bit_hard` proporciona un ejemplo concreto para `s=0`.

`simulate` sustituye cada consulta por un circuito de tamaño a lo sumo `d`. Con `q` puertas ordinarias y `r` consultas, el costo queda acotado por `q+r*d`. La hipótesis `compat` exige que las funciones iniciales del circuito consultado, después de aplicar el mapa de entrada, estén disponibles gratuitamente en el circuito exterior.

`no_local_reduction` combina ambos resultados. Si existe una función difícil alcanzable y `q+r*(2*s+1) ≤ t`, una transformación de la forma indicada no puede preservar ambos sentidos de la pertenencia al umbral para todas las funciones de tamaño a lo sumo `2*s+1`. El resultado para fórmulas aparece como `local_obstruction`.

## Alcance y límites

La representación de circuitos usa funciones extensionales y conjuntos, con puertas AND, OR y NOT. No se ha formalizado la equivalencia con una codificación sintáctica estándar ni el conteo asintótico de circuitos. La existencia de una función difícil es una hipótesis del teorema general. Tampoco se cubren transformaciones que inspeccionan globalmente una tabla en tiempo polinómico en su longitud.

La obstrucción se refiere al modelo local de [08](08-obstruccion-transferencia-local.md). No demuestra P ≠ NP ni descarta otras reducciones. Para usarla en una prueba mayor habría que justificar las hipótesis en el modelo elegido.

## Verificación

Desde la raíz, con Lean 4.33.1 instalado mediante Elan:

```bash
elan run leanprover/lean4:v4.33.1 lean research/ThresholdCircuit.lean
elan run leanprover/lean4:v4.33.1 lean research/ThresholdFormula.lean
```

Los comandos muestran las dependencias axiomáticas de los teoremas principales. En la ejecución verificada aparecen únicamente `propext`, `Classical.choice` y `Quot.sound` según el teorema.
