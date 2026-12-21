# Investigación 28 — Cotas AC⁰ para MCSP aproximado

## Resultado

La promesa de [25](25-mcsp-aproximado-uniforme.md) no tiene separadores AC⁰ de tamaño polinómico en `N`, incluso sin uniformidad. Aquí AC⁰ permite puertas AND y OR de fan-in ilimitado, NOT en las entradas y profundidad constante. La cota no cubre circuitos generales.

## Distribución positiva

Con los parámetros de la nota 25, sea `k=⌊s/(32ℓ²)⌋`. Para `ℓ` suficientemente grande, `1≤k≤N` y `k` supera cualquier potencia fija de `ℓ`. Identificar los `N` índices con elementos de `F=GF(2^ℓ)`. Elegir `k` coeficientes independientes uniformes en `F` y evaluar el polinomio de grado menor que `k` en cada índice. La tabla contiene una coordenada fija del resultado en una base de `F` sobre `F₂`.

En cualesquiera `k` índices distintos, la matriz de Vandermonde es invertible. Los valores de campo son independientes y uniformes, y sus coordenadas elegidas son bits independientes uniformes. Lo mismo vale para menos de `k` índices.

Cada tabla obtenida es positiva. Para verlo, representar el campo por polinomios binarios módulo un irreducible mónico de grado `ℓ`. Una multiplicación escolar usa `ℓ²` AND y a lo sumo `ℓ²` XOR para acumular productos. La reducción de los `ℓ−1` coeficientes altos requiere a lo sumo `ℓ(ℓ−1)` XOR sobre los coeficientes inferiores. Un XOR cuesta cuatro puertas AND, OR y NOT. La multiplicación cuesta así a lo sumo `9ℓ²` puertas. Sumar un coeficiente fijo requiere a lo sumo `ℓ` NOT. La evaluación de Horner con coeficientes fijados usa `k−1` multiplicaciones y sumas, y queda dentro de `s`. Las constantes se pueden generar con dos puertas a partir de una entrada. Se permite fijar el polinomio en cada circuito de la tabla.

## Distribución uniforme y separación

Una tabla uniforme pertenece a la clase negativa salvo con probabilidad a lo sumo `2^(q−N)(N+1)^d`, con `q` y `d=⌈N/v⌉` de la nota 25. Esta cantidad tiende a cero porque `q=o(N)` y `d log₂(N+1)=o(N)`.

Un separador acepta siempre la distribución anterior y acepta una tabla uniforme con probabilidad `o(1)`. Sin embargo, el [teorema de Braverman](https://www.cs.toronto.edu/~mbraverm/Papers/FoolAC0v7.pdf) establece que la independencia de orden `polylog(m)` basta para engañar circuitos AC⁰ de tamaño `m` y profundidad fija con error constante. Para `m=N^{O(1)}`, ese orden es una potencia fija de `ℓ`, menor que `k` para `ℓ` grande. La diferencia de aceptación tiende a uno y contradice el teorema con error, por ejemplo, `1/3`.

## Límites y comprobación

El resultado excluye profundidad constante y tamaño polinómico para esta promesa. Las puertas de un circuito general no satisfacen la hipótesis de Braverman. La implicación condicional de la nota 25 sigue requiriendo una cota para circuitos generales P-uniformes.

Ejecutar `python -B research/mcsp_ac0_check.py` desde la raíz. El script comprueba independencia en un campo pequeño. La existencia de la familia y la aplicación del teorema son los argumentos generales anteriores.
