# Investigación 25 — MCSP aproximado y circuitos uniformes casi lineales

## Criterio condicional

Sea `N=2^ℓ`, `s=v=2^⌈√ℓ⌉`. Considerar la promesa de distinguir tablas de funciones con circuitos de tamaño como máximo `s` de tablas a distancia de Hamming al menos `⌈N/v⌉` de todas esas funciones. Usamos puertas AND, OR y NOT de fan-in como máximo dos.

**Si P = NP**, este problema de promesa admite circuitos P-uniformes de tamaño `N^{1+o(1)}`. Por contraposición, demostrar que no admite circuitos P-uniformes de tamaño `N^{1+δ}` para alguna constante `δ>0` separaría P y NP. La cota inferior sigue abierta aquí.

## Demostración condicional

Hay a lo sumo `2^q` circuitos de tamaño `s`, con `q=O(s log(s+ℓ+2))` entero computable a partir de `s,ℓ`. Se obtiene contando listas de puertas y el índice de salida. Podemos usar `q=10(s+1)⌈log₂(s+ℓ+2)⌉` con una codificación de puertas de esta base y constantes.

Una ronda toma `r=v(q+2)` posiciones uniformes independientes de la tabla, con reemplazo. Acepta si existe un circuito de tamaño a lo sumo `s` que coincide con la tabla en todas las posiciones elegidas. Toda instancia positiva pasa cada ronda. Para una instancia negativa y un circuito fijo, la probabilidad de coincidencia es como máximo `(1−1/v)^r ≤ exp(−r/v)`. Por unión sobre los circuitos, la probabilidad de aceptar es como máximo `2^q exp(−q−2) < 1/4`.

Tomar `N` rondas independientes y exigir que todas acepten. Para una instancia negativa, la probabilidad de aceptación es menor que `4^{-N}`. Hay como máximo `2^N` tablas, por lo que existe una lista fija de posiciones que rechaza todas las negativas. Cada ronda puede usar su propio circuito como testigo.

La lista fija puede encontrarse en tiempo polinómico en `N` bajo P = NP. La condición de que una lista sea buena se expresa en la jerarquía polinómica. Para todo `x` y toda tupla de `N` circuitos candidatos, o alguno falla su ronda, o existe un circuito de tamaño `s` a distancia menor que `⌈N/v⌉` de `x`. La segunda opción excluye que `x` sea una instancia negativa. Las listas y los circuitos tienen longitud polinómica en `N`. Buscar la lista bit a bit usa consultas de prefijo en PH, que colapsa a P bajo la hipótesis.

El lenguaje que recibe una lista explícita de posiciones, sus bits observados y el límite `s` en unario, y pregunta si algún circuito pequeño coincide con ellos, pertenece a NP. Llamarlo `K`. Su entrada para una ronda tiene longitud `O(s+rℓ)` con una codificación delimitada razonable, o una longitud polinómica en esas cantidades. Como `s,v,q,r=N^{o(1)}`, la longitud es `N^{o(1)}`. Bajo P = NP, un algoritmo fijo para `K` se compila en circuitos de tamaño polinómico en esa longitud, construibles en tiempo polinómico en `N`.

Para cada ronda se conectan los bits de `x` de las posiciones elegidas a una copia del circuito de `K`, con las posiciones y los parámetros fijados. La conjunción de las `N` respuestas tiene tamaño `N^{1+o(1)}`. La búsqueda de la lista y la compilación proporcionan uniformidad en tiempo polinómico. Para longitudes que no sean potencias de dos se puede rechazar.

## Consecuencia no uniforme

Si `NP ⊆ P/poly`, el mismo lenguaje `K` tiene circuitos de tamaño polinómico en su longitud. Basta fijar una lista buena por longitud y conectar las `N` copias. Se obtiene `SIZE[N^{1+o(1)}]` sin garantizar que la lista o los circuitos se construyan en tiempo polinómico. Por tanto, una cota inferior no uniforme de `N^{1+δ}` para esta promesa implicaría `NP ⊄ P/poly`.

## Conteo finito de la amplificación

`research/SamplingAmplification.lean` demuestra `exists_separating_samples`. Para un conjunto de entradas negativas `D`, candidatos `S`, alfabeto de posiciones de tamaño `N` y a lo sumo `c` posiciones de acuerdo por par, basta que `|D| (|S| c^r)^t < (N^r)^t`. Entonces existen `t` rondas de `r` posiciones tales que cada negativa tiene una ronda que descarta a todos los candidatos. Aplicar `c=N−⌈N/v⌉`, `|D|≤2^N`, `|S|≤2^q` y `t=N` recupera el argumento anterior. El paso analítico que verifica la desigualdad con `r=v(q+2)` permanece en la prueba escrita.

Desde `formalization/`, ejecutar `lake env lean ../research/SamplingAmplification.lean` con Mathlib instalado.

## Relación con la literatura

Atserias y Müller estudian magnificación general y uniforme de MCSP en [Simple general magnification of circuit lower bounds](https://arxiv.org/abs/2503.24061), especialmente la sección 5. El teorema 27 usa una hipótesis de colapso distinta y alcanza parámetros constantes más precisos. El argumento anterior usa muestreo directo y sacrifica precisión en el exponente para obtener una consecuencia de P = NP en este régimen subpolinómico. No se afirma prioridad para esta observación.

## Próxima comprobación matemática

Una cota para algoritmos de consulta, fórmulas o circuitos de profundidad limitada no basta. Hace falta una cota de tamaño superlineal polinómico para circuitos generales P-uniformes en este problema de promesa. Una cota no uniforme del mismo tamaño también sería suficiente. Revisar si el método propuesto explota la uniformidad o demuestra la cota no uniforme más fuerte.
