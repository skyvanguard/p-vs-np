# Investigación 46 — Muestreo con pocas puertas simétricas o umbral

## Resultado condicionado a teoremas publicados

Para cada profundidad constante `d` y cada constante `0 < η < 0.1245`, la ruta de [45](45-muestreo-simetrico-uniforme.md) se extiende a circuitos de tamaño polinómico y profundidad `d` con a lo sumo `n^η` puertas `SYM` o `THR` en total. Las demás puertas son `AND`, `OR` y `NOT`. Se admiten ambas clases especiales intercaladas. Con la uniformidad LOGTIME y la simulación de Santhanam, su teorema 21 da que NP no está contenida en esa clase uniforme. El modelo debe fijar una representación de puertas que permita simulación polinómica.

Esta es una deducción matemática a partir de resultados externos. No está formalizada en Lean y no separa P de NP. Tampoco cubre `ACC⁰` general.

## Parámetros y construcción

El teorema 4 de Servedio y Tan proporciona una función `H` explícita, computable en tiempo polinómico, con acuerdo a lo sumo `1/2 + exp(−Ω(q^0.249))` frente a circuitos de `q` entradas, profundidad constante, tamaño hasta `q^(τ log₂ q)` y hasta `q^0.249` puertas especiales. Aquí `τ > 0` es la constante del teorema.

Elegir racionales `δ` y `B` tales que `η/0.249 < δ < 1/2` y `0 < B < τ δ²/2`. Para longitud `n`, poner `u = ⌈log₂ n⌉`, `q = 2^⌈δu⌉` y `S = 2^⌊Bu²⌋`. Para `n` suficientemente grande, `S ≥ n`. Sea `h = ⌈log_q S⌉`.

Usar el diseño sobre `GF(q)` de la nota 45. Cada uno de los `S` conjuntos contiene los pares `(z, p_i(z))` para `z ∈ GF(q)`, donde los dígitos de `i` en base `q` codifican un polinomio de grado menor que `h`. Las intersecciones tienen tamaño a lo sumo `h−1`. Aplicar `H` a los bits de cada conjunto de una semilla uniforme de `q²` bits y emitir solo las primeras `n` salidas.

## Garantía de muestreo

En la reconstrucción de Nisan–Wigderson, cada salida anterior restringida a la intersección se representa mediante una DNF de tamaño `O(h 2^h)`. El circuito reconstruido tiene profundidad constante, tamaño a lo sumo `S·2^O(h)·poly(h)` y conserva el número de puertas especiales. Se considera el generador conceptual de `S` salidas y se rellena el circuito distinguidor con entradas sin uso. Si hace falta invertir la salida, se añade una puerta `NOT`.

Se tiene `h = O(u)`, `log₂ q = δu + O(1)` y `log₂ S = Bu² + O(1)`. Por la elección de `B`, el tamaño reconstruido es menor que `q^(τ log₂ q)` para `n` grande. Además, `n^η ≤ q^0.249` y `exp(−Ω(q^0.249)) < 1/(3S)` eventualmente. El argumento híbrido de Nisan–Wigderson da error de distinción a lo sumo `1/3`. Cualquier tamaño polinómico en `n` queda por debajo de `S` eventualmente.

Si un circuito acepta al menos `2/3` de las asignaciones uniformes, alguna salida del generador lo satisface. Su masa es al menos `2^(−q²)`, que supera `n^k/2^n` para cada `k` fijo porque `q² = n^(2δ+o(1)) = o(n)`. Construir el campo por búsqueda, calcular los primeros `n` conjuntos y evaluar `H` cuesta tiempo polinómico en `n` con exponente independiente del tamaño del circuito recibido. Para longitudes pequeñas se puede usar una regla arbitraria. Así se obtiene el muestreador requerido por Santhanam.

## Alcance y comprobación

La cota `η < 0.1245` proviene de `2δ < 1` y `η < 0.249δ`. Mejorarla requiere otra relación entre longitud de semilla, tamaño y presupuesto de puertas. El script `python -B research/nw_gate_budget_check.py` ilustra las desigualdades con aritmética racional. No verifica la dureza de `H` ni el teorema de magnificación.

Fuentes primarias — [Servedio y Tan, teoremas 4 y 11](https://arxiv.org/abs/1803.04553) y [Santhanam, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35). [Kumar, ITCS 2025](https://doi.org/10.4230/LIPIcs.ITCS.2025.68) mejora cotas de correlación para una puerta superior. Su adaptación a puertas intercaladas requiere verificar las hipótesis específicas antes de atribuirle una mejora de este resultado.
