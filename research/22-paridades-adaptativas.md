# Investigación 22 — Paridades adaptativas con circuitos pequeños

## Construcción y cota

La familia de [18](18-sesgo-y-recurrencias.md) permite aumentar el grado del campo. Sea `N=2^n`, `M≥n` y `F=GF(2^M)`. Elegimos `a,b` uniformes e independientes en `F` y definimos `y_i=ℓ(a b^i)` para `0≤i<N`, con `ℓ` lineal no nula.

Para cualquier conjunto no vacío de índices, el sesgo de su paridad es como máximo `ε=(N−1)/2^M`. Basta observar que el polinomio correspondiente tiene como máximo `N−1` raíces. Fuera de ellas, variar `a` hace uniforme la paridad.

Una prueba puede elegir cada máscara de paridad según las respuestas anteriores. Si realiza como máximo `r` consultas, la distancia de variación total entre su transcripción y la de una tabla uniforme es como máximo `(2^r−1)ε/2`. Cada hoja no vacía corresponde a un subespacio afín de codimensión `k≤r`. Por expansión en caracteres, su probabilidad difiere de `2^(−k)` en como máximo `(1−2^(−k))ε`. Hay como máximo `2^r` hojas. Sumar las diferencias absolutas y dividir entre dos da la cota. La misma cota vale para pruebas aleatorias independientes de la tabla, condicionando sus monedas.

## Tamaño y alcance

Para cualquier `µ>0` fijo, elegir `M=⌊N^(µ/3)⌋` cuando `µ≤1` da circuitos de tamaño `O(n M²)=o(N^µ)` mediante multiplicación de campo y exponenciación binaria. La representación del campo y las semillas se fijan para cada circuito. Para `r=⌊M/2⌋`, la distancia es como máximo `2^(n−M/2−1)`. Así, incluso consultas densas adaptativas de longitud exponencial en `n` quedan cubiertas por una distribución sobre tablas con circuitos pequeños.

Esto sigue siendo una limitación de un modelo de consultas. Una máquina puede leer toda la tabla y ejecutar otras operaciones. Además, cada secuencia tiene una recurrencia lineal de orden a lo sumo `M`, como en la nota 18. La prueba de recurrencia puede ser rápida para los valores pequeños de `µ` relevantes. No se obtiene una cota temporal para MCSP.

## Contexto bibliográfico

La conexión entre sesgo pequeño y árboles de decisión aparece también en Hoza y Lv, [Fooling Near-Maximal Decision Trees](https://eccc.weizmann.ac.il/report/2025/003/revision/1/download/), sección 1.2. Su objetivo incluye árboles de consultas a coordenadas con semillas cortas. La cota anterior permite consultas de paridad arbitrarias y se deduce directamente de la expansión de subespacios afines. No se presenta como un resultado nuevo de la literatura.

## Verificación finita

Ejecutar `python -B research/mcsp_adaptive_parity_check.py` desde la raíz. El script enumera semillas de un campo pequeño, comprueba los sesgos y contrasta transcripciones de árboles adaptativos con la distribución uniforme.
