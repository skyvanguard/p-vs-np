# Investigación 43 — Reducciones locales aleatorizadas

## Cota con semillas compartidas

Sea `G_r` una reducción con semilla uniforme en un conjunto finito `K` de tamaño `k>0`. Para cada semilla y salida `o`, sea `R_{r,o}` un conjunto de entradas que determina esa salida, con `|R_{r,o}|≤t`. Fijar una entrada positiva `x` y `b` bloques disjuntos `B_j` cuya inversión produce entradas negativas `x^j`.

Supongamos que la reducción produce una tabla positiva de la promesa MCSP con al menos `p` semillas sobre `x`, y una tabla negativa con al menos `q` semillas sobre cada `x^j`. Aquí `p,q` son cantidades de semillas. Si las tablas tienen `N` bits y la distancia exigida es `d`, entonces

`b·max(0,p+q−k)·d ≤ Σ_{r,o}|R_{r,o}| ≤ k·N·t`.

Para error de ambos lados a lo sumo `1/3`, la fracción de semillas simultáneamente correctas para cada pareja es al menos `1/3`. Así, `b·d ≤ 3N·t`. Si las entradas positivas siempre son correctas y las negativas tienen éxito al menos `1−ε`, resulta `(1−ε)·b·d ≤ N·t`.

## Prueba

Para cada `j`, los conjuntos de semillas correctas sobre `x` y `x^j` tienen intersección de tamaño al menos `p+q−k`. En cada pareja `(r,j)` de esa intersección, las dos imágenes difieren en al menos `d` salidas. Cada salida que cambia depende de algún bit de `B_j`. Para una semilla y salida fijas, la disjunción de los bloques permite contar a lo sumo `|R_{r,o}|` bloques. Sumar primero por bloque y luego por semilla y salida da la cota.

Es esencial comparar ambas entradas con la misma semilla. La prueba admite dependencias distintas para cada semilla. No limita reducciones de dependencia global ni determina la complejidad de un separador MCSP.

## Verificación

`randomized_bound` y `two_sided_bound` en `LocalReductionBound.lean` formalizan el conteo finito. Desde `formalization/`, ejecutar `lake env lean ../research/LocalReductionBound.lean`. La aplicación a probabilidades usa la distribución uniforme sobre `K`.
