# Investigación 32 — Conteo local para la promesa MCSP

## Criterio condicional más débil

Para los parámetros de [25](25-mcsp-aproximado-uniforme.md), supongamos que existe una constante `1≤a<2` tal que `PH ⊆ DTIME(2^{O(log^a n)})`. Entonces la promesa admite separadores P-uniformes de tamaño `N^{1+o(1)}`. Una cota inferior `N^{1+δ}` para cualquier `δ>0` implicaría que esa inclusión falla y, en particular, que P ≠ NP.

La idea es reemplazar la búsqueda global de muestras por una selección determinista de bloques basada en conteos aproximados sobre entradas cortas. Se usa el teorema de conteo aproximado de Stockmeyer en `FP^Σ₂P` ([enunciado y contexto](https://cseweb.ucsd.edu/classes/fa16/cse200-a/PH.pdf)). Para factor dos, el algoritmo devuelve cero exactamente cuando el conteo es cero.

## Bloques explícitos

Escribir `N=2^ℓ`, `s=v=2^⌈√ℓ⌉` y `d=⌈N/v⌉`. Tomar `m=⌈log₂(4ℓv)⌉` y `F=GF(2^m)`. Para cada par `A,B∈F`, formar el vector `z∈F₂^ℓ` cuya coordenada `i`, desde cero, es el primer bit de `AB^i` en una base fija. Sea `D` el multiconjunto de estos vectores. Su tamaño es `2^{2m}=O(ℓ²v²)`.

Para cualquier carácter no trivial de `F₂^ℓ`, su promedio sobre `D` tiene valor absoluto a lo sumo `β=1/(4v)`. En efecto, el carácter corresponde a un polinomio binario no nulo `P(B)` de grado menor que `ℓ`. Si `P(B)≠0`, el producto `AP(B)` es uniforme al variar `A` y su primer bit es equilibrado. La probabilidad de raíz es a lo sumo `ℓ/2^m≤β`.

Para cada `u∈F₂^ℓ`, definir el bloque `B_u=u+D`. Si `E` tiene densidad `α≥1/v`, la fracción de bloques que no intersectan `E` es a lo sumo `β²(1−α)/α≤1/16`. Por Parseval, la varianza de `|D|⁻¹ Σ_{z∈D} 1_E(u+z)` sobre `u` uniforme es a lo sumo `β² α(1−α)`. En un bloque que falla, su diferencia respecto a la media es `α`.

## Selección adaptativa

Fijar una codificación de circuitos de `q` bits como en la nota 25. Para la tabla de entrada `x`, mantener una lista de bloques elegidos y sus etiquetas observadas. El conjunto `V` contiene las descripciones válidas que coinciden con esas etiquetas. Inicialmente hay a lo sumo `2^q` descripciones.

Para cada `u`, contar aproximadamente `W_u=|{c∈V : c coincide con x en B_u}|` dentro de un factor dos. Es una instancia de conteo de testigos verificables en P sobre `q` bits. Elegir un bloque con el menor conteo estimado y añadir sus etiquetas a la lista. Repetir `q+1` veces. Aceptar si queda alguna descripción consistente.

Si `x` es positiva, su circuito sobrevive a todos los bloques. Si es negativa, cada candidato difiere de `x` en al menos `d` posiciones. El lema de bloques implica `promedio_u W_u≤|V|/16`. La elección con estimaciones de factor dos conserva a lo sumo `|V|/4` candidatos. Tras `q+1` iteraciones queda menos de uno, por lo que se rechaza.

## Tamaño y uniformidad

En cada paso se examinan `N` bloques. Las etiquetas de bloques anteriores se seleccionan mediante multiplexores sobre las `N` posibilidades. Cada consulta de conteo contiene a lo sumo `O((q+1)|D|ℓ+s+q)` bits, es decir, `2^{O(√ℓ)}`. Hay `N^{1+o(1)}` conexiones y operaciones fuera del conteo. Bajo la hipótesis, el algoritmo de conteo local se ejecuta en `2^{O(ℓ^{a/2})}=N^{o(1)}` tiempo. Su simulación en circuitos, junto con las comparaciones y los multiplexores, conserva tamaño `N^{1+o(1)}`. La generación del circuito es determinista y polinómica en `N`.

El campo se puede construir en tiempo `2^{O(m)}=N^{o(1)}` enumerando y probando polinomios irreducibles. El algoritmo de generación conoce `ℓ` y `v`. La hipótesis sobre PH sigue sin demostrarse.

## Comprobación finita

Ejecutar `python -B research/mcsp_block_count_check.py`. Comprueba el sesgo y la propiedad de bloques para un campo pequeño y simula la selección con conteos perturbados dentro del factor permitido. La prueba general usa Parseval y el teorema de conteo citado.

`research/LocalCounting.lean` formaliza el doble conteo, la selección por estimaciones y el agotamiento de candidatos. Desde `formalization/`, ejecutar `lake env lean ../research/LocalCounting.lean` con Mathlib instalado. El sesgo de los bloques y la hipótesis de complejidad permanecen en la demostración escrita.

`research/BiasEnergy.lean` formaliza los caracteres de Walsh, Parseval, la contracción de promedios de traslaciones y la cota de bloques fallidos mediante `block_misses`. Ejecutar `lake env lean ../research/BiasEnergy.lean` desde `formalization/`. El teorema recibe como hipótesis la cota de sesgo de los desplazamientos.

La nota [34](34-sesgo-campo-finito.md) formaliza la cota de sesgo para un campo finito y un funcional aditivo dados. La existencia y generación uniforme del campo siguen pendientes de formalización.
