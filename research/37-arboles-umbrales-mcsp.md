# Investigación 37 — Intersecciones y árboles de umbrales para MCSP

## Cotas para modelos de consulta

Para la promesa de [25](25-mcsp-aproximado-uniforme.md), fijar `0<η<1/6`. Para `ℓ` suficientemente grande, ningún árbol de decisión que consulte umbrales lineales de los bits de la tabla y tenga a lo sumo `2^{(1/6−η)√ℓ}` nodos puede separar YES y NO. Los pesos y umbrales pueden ser reales y variar entre nodos.

Para intersecciones de semiespacios, el límite se mejora a `2^{(1/4−η)√ℓ}` semiespacios para cualquier `0<η<1/4`. Ambas cotas son no uniformes. Un árbol consulta los bits originales en cada nodo y elige una rama según el resultado.

También queda excluida cualquier función booleana de a lo sumo `⌊(1/2−η)√ℓ⌋` semiespacios de los bits originales, para `0<η<1/2`. Esto incluye circuitos de dos capas de umbrales con ese número de puertas inferiores.

## Demostración

Usar la distribución `k`-independiente de tablas positivas de [28](28-cotas-ac0-mcsp.md), con `k=⌊2^⌈√ℓ⌉/(32ℓ²)⌋`. La transformación afín entre bits y signos conserva tanto la independencia como las consultas por semiespacios.

Gopalan y colaboradores prueban que, para signos uniformes, la independencia de orden suficientemente grande, `Õ(D⁴ S²)`, engaña árboles de tamaño `S` y profundidad `D` con error fijo `1/3`. Para una intersección de `m` semiespacios, el teorema 2.5 proporciona una cota superior de la esperanza mediante un polinomio de orden `Õ(m⁴)`. Basta esta dirección porque el separador acepta YES. Véanse los teoremas 1.5 y 2.5 y la proposición 2.3 de la [fuente](https://arxiv.org/abs/1001.1593).

En el árbol, `D≤S`, así que el requisito es `Õ(S⁶)`. Si `S≤2^{(1/6−η)√ℓ}`, su logaritmo es a lo sumo `(1−6η)√ℓ+O(log ℓ)`. Para la intersección, `m≤2^{(1/4−η)√ℓ}` da `(1−4η)√ℓ+O(log ℓ)`. En ambos casos queda por debajo de `log₂ k=√ℓ−O(log ℓ)`.

Un separador acepta toda tabla de la distribución positiva. Una tabla uniforme es negativa salvo con probabilidad `o(1)` por el conteo de [25](25-mcsp-aproximado-uniforme.md). La diferencia de aceptación tiende a uno y contradice la cota de error `1/3`. Para la intersección se usa el polinomio superior y la igualdad de esperanzas bajo `k`-independencia para polinomios de orden a lo sumo `k`.

Una función de `m` semiespacios se evalúa con un árbol de profundidad `m` y a lo sumo `2^m` hojas. El requisito `Õ(m⁴ 2^{2m})` queda por debajo de `k` cuando `m≤(1/2−η)√ℓ`. Esto prueba el corolario para dos capas.

## Límites

La cota cubre árboles de consultas lineales e intersecciones, con los tamaños indicados. Los circuitos con umbrales compuestos pueden reutilizar resultados y aplicar nuevos umbrales a ellos. Esta demostración no los excluye. El resultado depende del teorema externo de independencia limitada y no establece la cota para circuitos generales requerida en [25](25-mcsp-aproximado-uniforme.md).
