# Investigación 38 — Programas de ramificación de una lectura

## Resultado

Para cada constante `0<c<1/2` y `ℓ` suficientemente grande, la promesa de [25](25-mcsp-aproximado-uniforme.md) no admite un programa de ramificación de lectura única en orden lexicográfico con anchura a lo sumo `2^{2^{c√ℓ}}`. Las transiciones pueden variar por capa y ser arbitrarias. La anchura cuenta estados por capa. El resultado es no uniforme.

## Construcción

Sea `N=2^ℓ` y `W=2^{2^{c√ℓ}}`. Elegir `t` como la menor potencia de dos al menos `2(ℓ+log₂ W+2)`. Para `ℓ` grande, `t≤N` y `t=2^{c√ℓ+O(1)}`. Dividir la tabla en `2^k=N/t` bloques de `t` bits.

Identificar cada bloque con un elemento de `F=GF(2^t)`. Usar el generador de Nisan con semilla formada por un bloque `x` y `k` hashes afines independientes `h_j(y)=a_j y+b_j`. Los coeficientes son uniformes en `F`, incluido `a_j=0`. Esta familia es independiente por pares en entradas distintas. El generador produce `2^k` bloques por recursión, concatenando las salidas iniciadas en `x` y en `h_1(x)` con los hashes restantes.

La cota de Nisan para un programa de anchura `w` sobre estos bloques es `(2^k−1)w/(2√|F|)`. Un programa sobre los bits puede verse como uno sobre bloques, conservando la anchura y agrupando las transiciones. Si `w≤W`, el error es a lo sumo `1/8` por la elección de `t`.

## Circuitos para las tablas generadas

Fijar cualquier semilla. Para calcular un bit a partir de su índice de `ℓ` bits, separar el índice del bloque y la posición dentro del bloque. Los bits del índice del bloque indican qué hashes aplicar al elemento inicial, en orden. Cada paso calcula una multiplicación y una suma en el campo, y selecciona entre el resultado y el elemento anterior. Con una base polinómica fija, la multiplicación escolar y la reducción módulo un irreducible fijo cuestan `O(t²)` puertas AND/OR/NOT. La selección final de una coordenada cuesta `O(t)` puertas. El circuito completo usa `O(ℓt²+ℓ)` puertas, menos que `s=2^⌈√ℓ⌉` para `c<1/2` y `ℓ` grande.

Así, toda salida del generador es una tabla YES. Una tabla uniforme es NO salvo con probabilidad `o(1)` por el conteo de [25](25-mcsp-aproximado-uniforme.md). Un separador distinguiría ambas distribuciones con ventaja cercana a uno, contradiciendo la cota de Nisan.

## Alcance

El orden de lectura debe coincidir con el índice usado por el generador. El argumento también admite un orden cuya función de rango tenga circuitos suficientemente pequeños, incorporando su coste al límite `s`. No cubre órdenes arbitrarios dependientes de la entrada, múltiples lecturas ni circuitos generales.

Fuente — Noam Nisan, [Pseudorandom generators for space-bounded computation](https://doi.org/10.1007/BF01305237), 1992. La [exposición de la cota por bloques](https://www.cslib.io/cslib-frontier/CslibFrontier/Crypto/Primitives/PRG/Nisan.html) da el error utilizado. La aplicación a esta promesa es el argumento anterior.
