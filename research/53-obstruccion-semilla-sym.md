# Investigación 53 — Obstrucción de semilla para `SYM⁺`

## Ataque por prefijos

Sea `G_n : {0,1}^s → {0,1}^n` un generador independiente del circuito que se quiere satisfacer. Si `s+2 ≤ n`, tomar `w=s+2` y el conjunto `B` de prefijos de longitud `w` de sus salidas. Construir una puerta `NOR` sobre las conjunciones que reconocen cada prefijo de `B`.

El circuito acepta cuando el prefijo de la entrada no pertenece a `B`. Bajo entrada uniforme, la probabilidad de rechazo es `|B|/2^w ≤ 1/4`. Todas las salidas de `G_n` son rechazadas. El circuito tiene a lo sumo `2^s` conjunciones de aridad `s+2` y `O((s+2)2^s)` conexiones, además de las entradas.

Si `s=polylog(n)`, este circuito pertenece a `SYM⁺` de tamaño cuasipolinómico y aridad inferior polilogarítmica. Por tanto, un generador universal de semilla polilogarítmica no puede engañar a toda esa clase ni siquiera alcanzar todas sus instancias densas. Es una obstrucción para generadores independientes del circuito.

## Cuándo afecta al problema sucinto

El muestreo de Santhanam exige que un circuito pequeño `C` codifique el lenguaje de conexión directa del circuito grande `C′`. El ataque anterior produce `C′`. La existencia de `C` con tamaño a lo sumo `n` requiere una hipótesis adicional.

Una condición suficiente consiste en que cada una de las primeras `s+2` salidas de `G_n`, como función de la semilla, dependa de a lo sumo `(1−ε) log₂ n` posiciones, para algún `ε>0` fijo. Para cada salida se puede escribir una DNF con a lo sumo `2^((1−ε)log₂ n)` términos. Al seleccionar el índice de salida mediante sus bits, el predicado que determina el literal de cada conjunción de `C′` tiene una DNF de tamaño `n^(1−ε)·polylog(n)`, incluidas sus conexiones. Para `s=polylog(n)` esto es menor que `n` eventualmente. Los tipos de puerta y las demás conexiones se reconocen con comparaciones de índices de longitud `O(s+log n)` y tamaño polilogarítmico.

Así se obtiene un circuito `SYM⁺` pequeño que codifica `C′` bajo una codificación usual de conexiones por índices. Una implementación concreta debe comprobar esa codificación. La mera evaluación en tiempo polilogarítmico de un generador local no asegura por sí sola una representación `SYM⁺` de tamaño `n`.

## Límites

La obstrucción no descarta semillas superpolilogarítmicas, generadores dependientes de `C` ni generadores sin la condición de compresibilidad indicada. Tampoco establece una cota inferior para NP. Sugiere examinar el costo de evaluación local y la dependencia del circuito antes de buscar semillas más cortas.

`python -B research/sym_plus_seed_obstruction_check.py` comprueba el ataque en ejemplos finitos. La demostración general es el conteo de prefijos anterior. Véase [Santhanam, definición 17 y 18](https://doi.org/10.4230/LIPIcs.CCC.2023.35).
