# Investigación 31 — Frontera de parámetros y construcción uniforme

## Enumeración sin hipótesis

Para la promesa de [25](25-mcsp-aproximado-uniforme.md), permitir ahora cualquier límite computable `s(ℓ)` con `(s+1) log(s+ℓ+2)=o(ℓ)`, computable en tiempo polinómico en `N=2^ℓ`. Para cualquier distancia `1≤d≤N` fijada de la misma forma, existen separadores P-uniformes de tamaño `N^{1+o(1)}` sin hipótesis de complejidad.

Enumerar las descripciones de circuitos de tamaño a lo sumo `s` requiere `2^{O((s+1)log(s+ℓ+2))}=N^{o(1)}` pasos salvo factores polinómicos en `s+ℓ`. Evaluar cada circuito en las `N` entradas produce una lista de tablas positivas. Para cada tabla, sumar los `N` bits de discrepancia con un sumador binario y comparar con `d`. La disyunción de las comparaciones estrictas acepta exactamente las tablas a distancia menor que `d` de alguna positiva. Cada comparación usa `O(N log N)` puertas de fan-in dos mediante sumadores con acarreo. El costo total es `N^{1+o(1)}` y la construcción se ejecuta en tiempo polinómico en `N`. El índice de cada puerta añade factores logarítmicos al tamaño de la descripción.

Esta observación impide buscar una cota superlineal polinómica en ese régimen mediante la misma promesa. El límite interno de la nota 25 es mucho mayor y la enumeración no da allí una cota casi lineal.

## Construcción aleatoria para el régimen principal

Con los parámetros de 25, se pueden generar circuitos con puertas de oráculo para el lenguaje NP `K` de esa nota en tiempo `N^{1+o(1)}`. El generador elige `N` rondas independientes de `r=v(q+2)` posiciones y conecta una consulta a `K` por ronda. La salida es la conjunción. El costo de las conexiones y la descripción de las consultas es `O(N(s+rℓ))` salvo factores logarítmicos. Una tabla positiva siempre pasa. Una negativa pasa con probabilidad menor que `4^-N`. Por unión sobre las tablas, la probabilidad de que el circuito generado falle en alguna entrada prometida es menor que `2^-N`.

Las puertas `K` son oráculos y no puertas booleanas ordinarias. El generador aleatorio tampoco certifica que una lista concreta sea buena. Para eliminar ambos recursos hacen falta los argumentos condicionales de 25 o un método adicional.

## Comprobación finita

Ejecutar `python -B research/mcsp_small_size_check.py`. El script enumera circuitos pequeños, construye una red AND/OR/NOT para la distancia y verifica todas las tablas de entrada en dos casos. La afirmación asintótica se apoya en el conteo anterior.
