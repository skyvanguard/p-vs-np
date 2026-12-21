# Investigación 34 — Sesgo de los desplazamientos sobre campos finitos

## Resultado verificado

`research/FieldBias.lean` demuestra la cota de sesgo usada en [32](32-conteo-local-mcsp.md). La construcción sigue el método de polinomios y evaluación sobre campos finitos de Alon, Goldreich, Håstad y Peralta.

Sea `K` un campo finito de cardinal `q` y `L : K →+ ZMod 2` un funcional aditivo con `L(t)=1` para algún `t`. Para `b,c∈K`, el desplazamiento tiene coordenadas `L(cb^i)`, con `0≤i<ℓ`. Cada carácter no trivial define un polinomio `P` no nulo de grado menor que `ℓ`, con coeficientes binarios. Al sumar el signo sobre `c`, cada `b` con `P(b)≠0` aporta cero por traslación. Cada raíz aporta `q`. Hay a lo sumo `ℓ` raíces, así que el valor absoluto del promedio sobre los `q²` pares es como máximo `ℓ/q`.

El lema `shift_bias` formaliza esta desigualdad. `walsh_product` identifica el signo de la paridad con el producto de signos de las coordenadas. La representación usa pares con multiplicidad, como requiere el promedio.

## Aplicación y límites

Si `q≥4ℓv`, la cota es `1/(4v)`, suficiente para `block_misses` en `BiasEnergy.lean` junto con la hipótesis de densidad de la nota 32. El campo y el funcional se reciben como parámetros. Quedan pendientes su construcción formal para cada potencia de dos y las cotas de uniformidad de la generación. La hipótesis de complejidad de la nota 32 sigue siendo condicional.

Desde `formalization/`, ejecutar `lake env lean ../research/FieldBias.lean`. Los resultados principales solo usan los axiomas habituales de Lean indicados por `#print axioms`.

## Fuente

N. Alon, O. Goldreich, J. Håstad y R. Peralta, [Simple Constructions of Almost k-wise Independent Random Variables](https://doi.org/10.1002/rsa.3240030308), 1992. Véase también la exposición de [Ryan O'Donnell, capítulo 14](https://xieyangxinyu.github.io/assets/Analysis%20of%20Boolean%20Functions.pdf) para la construcción de bajo sesgo.
