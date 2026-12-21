# Investigación 41 — Circuitos pequeños con gran frontera

## Obstrucción

La cota de [40](40-frontera-viva-circuitos.md) no se convierte en una cota de tamaño mediante una simulación general de circuitos pequeños por programas de una lectura. Hay funciones con circuitos de tamaño `O(N)` que requieren anchura `2^{Ω(√N)}` en todo orden fijo de lectura.

Tomar una rejilla de `m×m`, con `m` par y `N=m²`. Para cada vértice hay un bit `x_u`. Definir `f(x)=∧_{uv∈E}(x_u∨x_v)`. La fórmula y su circuito binario tienen tamaño `O(N)`.

## Prueba de anchura

En cualquier orden, separar los primeros `N/2` vértices de los restantes. Hay al menos `m/2` aristas que cruzan el corte. Si al menos `m/2` filas contienen vértices de ambos lados, cada una aporta una arista horizontal. En caso contrario existe una fila de cada lado por completo, pues cada lado tiene `m²/2` vértices. Cada columna aporta entonces una arista vertical.

Como el grado máximo es cuatro, una selección voraz de aristas del corte obtiene un emparejamiento inducido de al menos `m/64` aristas. Al elegir `uv`, eliminar las aristas incidentes a un vértice de los vecindarios cerrados de `u` o `v`. Se eliminan a lo sumo `2·4²=32` aristas por elección. Escribir las elegidas como `u_i v_i`, con `u_i` en el primer lado.

Fijar a uno todos los bits ajenos a los extremos elegidos. Para cada asignación de los `u_i`, la función residual sobre los `v_i` es `∧_{i:u_i=0} x_{v_i}`. Estas `2^h` funciones son distintas para un emparejamiento de tamaño `h`. Dos prefijos con funciones residuales distintas deben llegar a estados distintos. La anchura en el corte es al menos `2^h≥2^{m/64}`.

## Consecuencia

Por la simulación de la nota 40, todo orden topológico de un circuito que compute esta función exacta tiene una frontera viva de al menos `m/64` bits. Para `N=2^ℓ` con `ℓ` par, esto supera `2^{c√ℓ}` para cualquier `c` fijo. El ejemplo no separa la promesa MCSP. Muestra por qué hace falta una propiedad adicional de sus separadores para obtener una cota general de tamaño.

Comprobar cortes y funciones residuales en rejillas pequeñas con `python -B research/grid_frontier_check.py`.
