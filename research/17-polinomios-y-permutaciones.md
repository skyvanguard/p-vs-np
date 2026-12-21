# Investigación 17 — Una prueba contra generadores polinómicos

## Enunciado

Identificar los n bits de una entrada con un elemento de F=GF(2ⁿ). Sea `k=2ᵇ`, con `b+1≤n`, y elegir un polinomio P sobre F de grado menor que k. La salida en la posición x es `ℓ(P(π(x)))`, donde ℓ es una forma lineal no nula de F sobre F₂ y π una permutación de los n bits.

Si π pertenece a una familia pública de D permutaciones, se puede distinguir esta distribución de una tabla uniforme. Esto vale incluso si P y π se eligen conjuntamente. Para `L=⌈log₂(4D)⌉` y `2^(n−b−1)≥L`, la prueba acepta toda tabla generada y a lo sumo un cuarto de las tablas uniformes.

## Demostración

En coordenadas binarias de y, la función `ℓ(P(y))` tiene grado algebraico a lo sumo b. En efecto, `y↦y^(2^i)` es lineal sobre F₂ y la multiplicación de dos elementos de F es bilineal. El monomio yʲ tiene grado a lo sumo el número de unos de j, que no supera b para `0≤j<2ᵇ`. Aplicar ℓ conserva la cota.

Fijar los n−b−1 bits altos de y define un subcubo de dimensión b+1. La suma módulo dos de una función de grado ≤b en ese subcubo es cero. Para cada π candidata, tomar L subcubos distintos y calcular la paridad de los bits de la tabla en sus preimágenes. Aceptar si alguna candidata tiene las L paridades a cero.

La π elegida satisface todas las pruebas. Bajo una tabla uniforme, las preimágenes para una π fija son disjuntas y no vacías, por lo que sus paridades son independientes y uniformes. La unión sobre D candidatas tiene probabilidad a lo sumo `D·2^(−L)≤1/4`.

## Costo y alcance

Hay otra prueba que evita enumerar mapas. Si cada coordenada de π tiene grado algebraico ≤d, la composición `ℓ(P(π(x)))` tiene grado ≤bd. Cuando `bd<n`, la paridad de cualquier subcubo de dimensión `bd+1` es cero. Basta examinar un subcubo fijo para distinguir de una tabla uniforme con ventaja 1/2. El mapa puede ser desconocido, depender de P y variar entre muestras. Tampoco necesita ser una permutación. En particular, el resultado cubre mapas afines arbitrarios para todo b<n.

Esta segunda prueba es útil cuando `bd<n`. La prueba de la familia pública anterior puede aplicarse aunque el mapa tenga grado alto, siempre que haya pocas candidatas conocidas.

Si D es polinómico en n y cada π se evalúa uniformemente en tiempo polinómico en n, la prueba puede implementarse en una cinta de trabajo en tiempo `N·poly(n)`, con N=2ⁿ. Se guarda una paridad por candidata y subcubo. Si la longitud no se conoce al inicio, se copia la entrada una vez y se recorre la copia con un contador y un espacio auxiliar móvil de tamaño polinómico en n. Cada posición requiere tiempo polinómico en n. Esto queda por debajo de `N^1.01` asintóticamente.

La elección aleatoria uniforme de los k coeficientes de P da independencia k a k de las salidas para cualquier π fija, por invertibilidad de Vandermonde. Si la elección de π depende de P, esa independencia no está garantizada. El distinguidor anterior no necesita independencia.

La familia parece atractiva porque evaluar P por Horner cuesta `O(k·n²)` puertas con multiplicación de campo por circuitos booleanos, más el costo de π. Se puede tomar `b≈µn−O(log n)` para mantener el tamaño por debajo de `2^(µn)`. La prueba descarta estas familias pequeñas de cambios de índices como fuente de pseudorandomicidad frente al modelo temporal de [06](06-una-cinta-y-umbrales.md). No descarta permutaciones de familias grandes ni demuestra una cota de MCSP.

## Comprobación finita

```bash
python -B research/mcsp_polynomial_check.py
```

El script usa campos pequeños, verifica las paridades de las tablas generadas y enumera tablas uniformes para un caso pequeño. El argumento general se encuentra arriba.
