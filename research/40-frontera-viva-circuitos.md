# Investigación 40 — Frontera de valores vivos en circuitos

## Criterio estructural

Fijar un orden topológico de evaluación de un circuito booleano. Cada entrada aparece como un único vértice fuente. Un valor está vivo si ya fue calculado y tiene algún uso posterior en el orden. Conservar también la salida hasta el final. Sea `b` el máximo número de valores vivos en un corte del orden.

El circuito se simula mediante un programa de ramificación de lectura única y anchura a lo sumo `2^b`. Se leen los vértices de entrada en su orden topológico. Entre lecturas se evalúan las puertas previstas y se descartan los valores después de su último uso. Cada estado codifica los valores vivos en el corte correspondiente. Las operaciones intermedias se incorporan a la transición, que puede depender de la capa. Las entradas sin uso se añaden al final.

Por [39](39-ramificacion-cualquier-orden.md), para cada `0<c<1/2` y `ℓ` suficientemente grande, ningún circuito con un orden topológico de `b≤2^{c√ℓ}` puede separar la promesa de [25](25-mcsp-aproximado-uniforme.md). Esto vale aunque las puertas y el orden se elijan de forma no uniforme.

## Consecuencias y límite

Todo separador debe tener más de `2^{c√ℓ}` valores vivos en algún corte de **cada** orden topológico. Esta medida depende de la representación del circuito. Un circuito pequeño puede tener una frontera grande, por lo que la cota no implica una cota superlineal de tamaño.

Las fórmulas binarias de lectura única tienen un orden con `O(log N)` valores vivos mediante el recorrido del subárbol mayor primero, como se explica en la nota 39. Para fórmulas con variables repetidas, hay que contar también las entradas conservadas hasta su último uso.

El objetivo siguiente es relacionar una frontera grande con un coste de tamaño para una representación restringida adicional. Para circuitos generales no se conoce aquí una relación que fuerce tamaño `N^{1+δ}`.

La simulación finita se comprueba con `python -B research/live_frontier_check.py` desde la raíz.
