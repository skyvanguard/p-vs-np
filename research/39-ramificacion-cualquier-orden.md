# Investigación 39 — Una lectura en cualquier orden fijo

## Resultado

Para cada `0<c<1/2` y `ℓ` suficientemente grande, la promesa de [25](25-mcsp-aproximado-uniforme.md) no admite programas de ramificación de lectura única y anchura `w≤2^{2^{c√ℓ}}`, incluso si cada programa elige su propio orden fijo de variables. Las transiciones pueden variar por capa. El resultado amplía [38](38-ramificacion-una-lectura.md) al eliminar la restricción de orden lexicográfico.

## Distribución y error

Escribir `n=2^ℓ` y usar la anchura máxima entera `w` del régimen. La construcción de Forbes y Kelley toma muestras independientes `D_i` de una distribución `2k`-independiente y `T_i` de una `k`-independiente. Define `G_0=1^n` y `G_{i+1}=D_i+T_i∧G_i`, con operaciones bit a bit en `F₂`.

Su análisis por matrices de transición da un error a lo sumo `r n w / 2^{k/2} + 2 n √w / 2^r` tras `r` rondas. Es la suma de los errores del lema 6.3 y del caso base de la sección 6.1. Tomar `k=⌈8 log₂ n+2 log₂ w⌉` y `r=⌈3 log₂ n+½ log₂ w⌉`. Como `r≤n` para `ℓ` grande, el error es a lo sumo `3/n²`. El análisis se aplica tras reordenar las variables de cualquier programa fijo, pues solo usa independencia limitada y el orden de sus capas.

## Tamaño de las tablas positivas

Representar cada muestra independiente mediante un polinomio de grado menor que `2k` sobre `GF(2^ℓ)`. Evaluarlo en el índice de la tabla y tomar una coordenada binaria produce la independencia requerida por Vandermonde. Fijados todos los coeficientes, evaluar los polinomios de cada ronda por Horner cuesta `O(r k ℓ²)` puertas AND/OR/NOT con aritmética escolar. La recurrencia añade `O(r)` puertas.

En el régimen elegido, `r,k=O(ℓ+2^{c√ℓ})`. El tamaño es `2^{2c√ℓ+O(log ℓ)}`, menor que `s=2^⌈√ℓ⌉` para `ℓ` grande. Toda salida es YES. Una tabla uniforme es NO salvo con probabilidad `o(1)` por el conteo de la nota 25. Un separador tendría diferencia de aceptación cercana a uno, incompatible con la cota de error.

## Alcance

El orden puede depender del programa, pero queda fijado antes de leer la entrada. La prueba no cubre órdenes adaptativos, lecturas repetidas ni circuitos generales. El argumento usa el teorema externo de Forbes y Kelley.

## Consecuencia para fórmulas de lectura única

Una fórmula binaria en la que cada variable aparece una sola vez se evalúa mediante un programa de lectura única de anchura `O(n)` para algún orden fijo de sus `n` variables. En cada nodo se evalúa primero el subárbol con más hojas y luego el otro. El resultado del primero ocupa un bit mientras se evalúa el segundo. Cada bit pendiente corresponde a un descenso al subárbol menor, que tiene a lo sumo la mitad de las hojas del padre. Hay como máximo `⌊log₂ n⌋` bits pendientes, más un número constante de bits de trabajo.

El recorrido y las operaciones internas se fijan al conocer la fórmula. Las operaciones entre dos lecturas se incorporan a la transición siguiente. Las variables ausentes se pueden leer al final sin cambiar el resultado. Por tanto, la cota excluye todas las fórmulas binarias de lectura única sobre la tabla. No se aplica a fórmulas que repiten variables.

Fuente — Michael A. Forbes y Zander Kelley, [Pseudorandom Generators for Read-Once Branching Programs, in Any Order](https://arxiv.org/abs/1808.06265), secciones 4 y 6. La comprobación finita de independencia de las evaluaciones está en `mcsp_ac0_check.py`.
