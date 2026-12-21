# Investigación 21 — Distancia entre cabezales y simulación

## Dos modelos distintos

La magnificación descrita en [06](06-una-cinta-y-umbrales.md) usa una cinta de trabajo bidireccional y otra de entrada de solo lectura y avance único. Una máquina de una sola cinta con la entrada inicialmente escrita tiene un único cabezal para ambas tareas.

[Quantavane](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/) anuncia una cota para MCSP en el segundo modelo. La página indica que las partes de máquina tienen comprobaciones Lean, que las hipótesis sobre circuitos entran como supuestos y que el resultado aún no tiene revisión por pares. No se verificó aquí el desarrollo completo. Su enunciado público no proporciona la cota en el primer modelo que requiere la magnificación.

## Lema de simulación con distancia

Sea M una máquina determinista del primer modelo. En una ejecución sobre w, sean pₜ la posición del cabezal de entrada y hₜ la del cabezal de trabajo, medidas desde sus orígenes al inicio. Si M termina tras T pasos, existe una máquina de una sola cinta que decide lo mismo en tiempo

`O(1 + T + Σ_{t<T} |pₜ−hₜ|)`.

En particular, si la distancia es siempre a lo sumo D, la cota es `O(1+T(D+1))`. El simulador es fijo para M y no necesita conocer D.

**Demostración.** Usar pistas de una sola cinta para la entrada original, la cinta de trabajo simulada y dos marcas de posición. Al inicio ambas marcas están en el origen. El cabezal físico se sitúa en la marca de trabajo. En cada paso guarda en el control finito el símbolo de trabajo y el estado de M, viaja hasta la marca de entrada y lee el símbolo. Calcula la transición, actualiza la marca de entrada a lo sumo una celda y vuelve a la marca de trabajo. Allí escribe el nuevo símbolo y mueve esa marca como indique M.

El control puede recordar si la marca de entrada está a la izquierda, a la derecha o coincide con la de trabajo. Al mover cada marca a lo sumo una celda, las coincidencias y cruces se detectan localmente y se actualiza ese orden. Cada viaje cuesta `O(1+|pₜ−hₜ|)` pasos. Las pistas se codifican en un alfabeto finito y la entrada original permanece intacta. Una cinta semiinfinita puede representar las dos mitades del espacio de trabajo mediante pistas adicionales.

## Transferencia condicional

Supongamos que un lenguaje exige al menos L(N) pasos en una cinta con la entrada escrita, en el peor caso para cada longitud N considerada. Si M lo decide en el modelo con entrada separada y tiene distancia máxima D(N) en todas esas ejecuciones, entonces su tiempo de peor caso T(N) cumple `T(N)=Ω(L(N)/(D(N)+1))` cuando L(N) crece.

Para una hipotética cota `L(N)=Ω(N^(1+ν))`, un algoritmo de tiempo `O(N^1.01)` tendría que alcanzar distancia `Ω(N^(ν−0.01))` para alguna entrada de cada longitud considerada, si ν>0.01. Esta consecuencia exige que la cota inferior se aplique al mismo lenguaje, codificación y longitudes. Sin una restricción sobre la distancia, el lema no da la cota buscada.

La diferencia de modelos es real. Para el lenguaje `x#rev(x)`, la entrada separada permite guardar x y compararlo en orden inverso en tiempo lineal. Una sola cinta necesita tiempo cuadrático en el peor caso por el argumento clásico de secuencias de cruce. El simulador paga la distancia creciente entre ambos cabezales.

## Comprobación finita

```bash
python -B research/head_distance_check.py
```

El script simula las pistas con un reconocedor de palíndromos y verifica el límite de movimientos físicos en entradas pequeñas. La demostración general del lema es la anterior.

## Próximo objetivo

Buscar una propiedad específica de algoritmos de MCSP que fuerce tiempo grande incluso cuando los cabezales pueden separarse. Una cota sobre algoritmos de distancia pequeña solo cubre una subclase. La simulación no establece P ≠ NP.

Fuentes adicionales: [Cheraghchi et al., STACS 2021](https://doi.org/10.4230/LIPIcs.STACS.2021.23) y [notas de Katz sobre secuencias de cruce](https://www.cs.umd.edu/~jkatz/complexity/f05/lower_bounds.pdf).
