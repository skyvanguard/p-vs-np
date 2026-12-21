# Investigación 26 — Entradas esenciales para MCSP aproximado

## Cota incondicional

Para la promesa de [25](25-mcsp-aproximado-uniforme.md), sea `d=⌈N/v⌉` y sea `2^q` una cota al número de tablas positivas. Un circuito de fan-in a lo sumo dos que separa la promesa necesita al menos `N−k` puertas si `k≤N` y

`2^q · Σ_{j=0}^{d−1} binom(k,j) < 2^k`.

En efecto, fijar cualquier conjunto `I` de `k` posiciones. Las tablas que valen cero fuera de `I` forman `2^k` posibilidades. Para cada tabla positiva, a lo sumo `Σ_{j<d} binom(k,j)` de ellas quedan a distancia menor que `d`, pues las diferencias dentro de `I` ya deben ser menores que `d`. La unión deja alguna tabla negativa. Un separador no puede ignorar todas las posiciones de `I`, ya que también debe aceptar la tabla cero. Por ello su grafo de salida alcanza al menos `N−k+1` entradas distintas. Un grafo conectado con `g` puertas de fan-in dos alcanza como máximo `g+1` entradas.

## Parámetros

Poner `Q=q ln 2+1` y `k=⌈2d+2√(dQ)+2Q⌉`. Si `k≤N`, Hoeffding da una fracción excluida por tabla positiva a lo sumo `exp(−(k−2d)²/(2k)) ≤ exp(−Q)`. Multiplicar por `2^q` da menos de uno. Con los parámetros de [25](25-mcsp-aproximado-uniforme.md), `q=o(d)` y `d=o(N)`, por lo que la cota resulta `N−(2+o(1))N/v` puertas.

Esta cota vale para cualquier separador, incluso no uniforme. No alcanza `N^{1+δ}`. La sensibilidad de una sola entrada tampoco basta para esta promesa, porque la distancia exigida entre casos positivos y negativos crece con `N`.

## Comprobación finita

Ejecutar `python -B research/mcsp_essential_check.py` desde la raíz. El script verifica por enumeración el argumento de cobertura en una familia pequeña de tablas.

`research/EssentialInputs.lean` formaliza el conteo finito y la variación del separador mediante `exists_far` y `separator_varies`. Desde `formalization/`, ejecutar `lake env lean ../research/EssentialInputs.lean` con Mathlib instalado. La estimación de Hoeffding y el conteo del grafo de puertas permanecen en la demostración escrita.
