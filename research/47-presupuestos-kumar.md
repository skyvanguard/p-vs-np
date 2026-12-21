# Investigación 47 — Presupuestos de puertas con las cotas de Kumar

## Resultado para familias separadas

La construcción de [46](46-muestreo-con-pocas-puertas.md) admite presupuestos mayores al sustituir la cota de correlación por el teorema 4.12 de Kumar. Para cada profundidad constante `d`, la misma ruta da que NP no está contenida en circuitos de tamaño polinómico, profundidad `d` y uniformidad LOGTIME con a lo sumo `n^η` puertas especiales, en estas dos familias por separado.

- Solo puertas `SYM` especiales, para cualquier constante `0 < η < 0.495`.
- Solo puertas `THR` especiales, para cualquier constante `0 < η < 0.245`.

Las demás puertas son `AND`, `OR` y `NOT`. Se requiere una representación polinómicamente simulable de las puertas. La afirmación usa la noción de uniformidad de Santhanam. No establece la misma cota para mezclas arbitrarias de `SYM` y `THR`.

## Derivación

El teorema 4.12 de Kumar construye una función explícita con correlación exponencialmente pequeña frente a circuitos `AC⁰` de tamaño cuasipolinómico que permiten hasta `q^0.996` puertas `SYM`, o hasta `q^0.49` puertas `THR`. Aquí `q` es la longitud de entrada. Usamos presupuestos algo menores para dejar margen en las desigualdades.

Sea `σ = 0.99` para `SYM` y `σ = 0.49` para `THR`. Elegir un racional `δ` con `η/σ < δ < 1/2`. Como en [46](46-muestreo-con-pocas-puertas.md), para `u = ⌈log₂ n⌉` tomar `q = 2^⌈δu⌉`, `S = 2^⌊Bu²⌋` y `h = ⌈log_q S⌉`. Escoger `B > 0` suficientemente pequeño para que el tamaño reconstruido `S·2^O(h)·poly(h)` quede dentro del límite cuasipolinómico del teorema para la profundidad ampliada. Esto es posible porque `log q = δu + O(1)` y `h = O(u)`.

El diseño sobre `GF(q)` produce las primeras `n` salidas de un generador conceptual de `S` bits. La reconstrucción de Nisan–Wigderson sustituye entradas por funciones DNF y conserva el número de puertas especiales. Se cumple `n^η ≤ q^σ`. La correlación `2^(−Ω(q^σ))` es menor que `1/(3S)` para `n` suficientemente grande. Por ello el generador distingue con error a lo sumo `1/3` frente a circuitos de tamaño polinómico en `n` de la familia elegida.

La semilla tiene `q² = o(n)` bits. Si el circuito acepta al menos dos tercios de las entradas, una salida satisfactoria tiene masa al menos `2^(−q²)`, que supera `n^k/2^n` para cada `k` fijo. El muestreador ignora la descripción del circuito y calcula únicamente las primeras `n` salidas en tiempo polinómico de exponente independiente del tamaño del circuito. La evaluación de la función explícita y la construcción del campo son polinómicas en `q`. Se aplica entonces el teorema 21 de Santhanam.

## Alcance

La prueba depende de resultados externos y no está formalizada en Lean. El límite `δ < 1/2` procede del diseño con semilla `q²`. Este argumento no cubre `ACC⁰` general ni resuelve P vs NP. El script `python -B research/nw_gate_budget_check.py` comprueba ejemplos de las desigualdades, sin verificar las cotas de correlación.

Fuentes primarias — [Kumar, *New Pseudorandom Generators and Correlation Bounds Using Extractors*, versión arXiv, teoremas 4.12 y 3.16](https://arxiv.org/html/2501.02653), [versión ITCS](https://doi.org/10.4230/LIPIcs.ITCS.2025.68), [Santhanam, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35).
