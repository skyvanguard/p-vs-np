# Investigación 23 — Un criterio de separación mediante adivinación efectiva

## Resultado publicado

[TEOREMA, condicional] Salamon y Wehar demuestran que si existe una constante `c>1` tal que `DTIME(n^c) ⊆ NTIGU(n, polylog(n))`, entonces `P ⊊ NTIME(n)`. Aquí `NTIGU` limita tanto el tiempo de una máquina multitape no determinista como el número de bits de elección. La conclusión implica `P ≠ NP` porque `NTIME(n) ⊆ NP`. Véase el teorema 1 de [Salamon y Wehar](https://arxiv.org/abs/2111.02138), publicado en Theory of Computing Systems, [DOI](https://doi.org/10.1007/s00224-023-10119-x).

## Un único lenguaje suficiente

El siguiente criterio es un corolario del teorema. Fijar una codificación binaria autodelimitada de máquinas multitape deterministas y definir `U₃` sobre pares codificados `(M,x)`. Se acepta si `M` acepta `x` en a lo sumo `|⟨M,x⟩|³` pasos. Se rechazan las codificaciones inválidas. Una máquina universal puede decidir este lenguaje en tiempo polinómico en la longitud de entrada para el modelo de máquinas codificado.

Si `U₃ ∈ NTIGU(n, polylog(n))`, entonces `P ≠ NP`. En efecto, para cualquier lenguaje decidido por una máquina fija `M` en tiempo `O(n²)`, la transformación `x ↦ ⟨M,x⟩` añade una cantidad constante de bits bajo una codificación de prefijo fijo para `M`. Para longitudes suficientemente grandes, el reloj cúbico cubre el tiempo de `M`. Las entradas excepcionales se pueden resolver con una tabla finita. Copiar la entrada y ejecutar el supuesto reconocedor de `U₃` conserva el tiempo lineal y el límite polilogarítmico de elecciones. Por tanto `DTIME(n²) ⊆ NTIGU(n, polylog(n))` y se aplica el teorema publicado.

El criterio es suficiente y exige un único algoritmo para todos los códigos de máquinas incluidos en `U₃`. La hipótesis original no está demostrada aquí. La clase `polylog(n)` admite un exponente constante para el algoritmo elegido.

## Objetivo de investigación

Buscar un verificador multitape que, sobre la entrada explícita de longitud `n`, decida `U₃` en `O(n)` pasos con `O((log n)^k)` elecciones para algún `k` fijo. Una propuesta debe contabilizar la lectura del código, la simulación y todas las elecciones en el peor caso. Un método que adivine una traza de longitud cúbica excede el presupuesto de elecciones. Las pruebas sobre máquinas concretas no verifican el criterio universal.

## Ruta relacionada

[Strassle y Subercaseaux](https://arxiv.org/abs/2611.11832) presentan un preprint que transfiere algoritmos para SAT y circuit-CSP a simulaciones deterministas de tiempo no determinista. Su teorema 1 da `NTIME[t] ⊆ DTIME[2^{O(t/√log t)}]` para `t(n)≥n`, a partir de resultados recientes sobre SAT. Esta cota no es polinómica para `t` polinómico en la entrada. La ruta de adivinación efectiva busca un recurso distinto y tampoco aporta por sí sola el algoritmo requerido.
