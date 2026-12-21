# Investigación 14 — Comunicación de una pasada y síntesis de circuitos

## Resultado

Fijar 0<α<1, n variables y s=⌊2^(αn)⌋ puertas AND, OR y NOT, con entradas y constantes gratuitas. Dividir la tabla de verdad por la primera variable. Alice recibe la mitad con esa variable a cero y Bob la mitad con ella a uno. Para decidir MCSP[s], la comunicación determinista mínima de un mensaje es

`(1+o(1)) s log₂ s` bits.

El cálculo local es ilimitado. La cota es para este corte y este modelo de comunicación. No da una cota superlineal de tiempo para máquinas de una cinta.

## Conteo superior

Sea S_n(s) el conjunto de funciones de n variables de tamaño a lo sumo s. Para contar las que tienen tamaño mínimo k, etiquetar sus k puertas. Un circuito mínimo no contiene dos puertas con la misma operación y los mismos predecesores ordenados, pues una se podría eliminar. Todo automorfismo que fija las entradas es la identidad, por inducción topológica sobre las puertas. Cada circuito mínimo da así k! circuitos etiquetados distintos.

Poniendo M=n+s+2, hay a lo sumo `M(3M²)^k` descripciones etiquetadas de k puertas, incluso si se permiten grafos inválidos. Por tanto,

`|S_n(s)| ≤ Σ_{k=0}^s M(3M²)^k/k! ≤ (s+1)M(3M²)^s/s!`.

La última desigualdad usa que los términos crecen hasta s. Como n=O(log s), Stirling da `log₂ |S_n(s)| ≤ s log₂ s + O(s)`. Alice puede enviar el índice de su prefijo entre los prefijos positivos, o un símbolo de rechazo. Esto requiere a lo sumo `⌈log₂(|S_n(s)|+1)⌉` bits.

## Conteo inferior

Primero, `log₂ |S_{n−1}(s)| ≥ (1−o(1))s log₂ s`. Para verlo, fijar cualquier constante 0<δ<1 y tomar `j=⌊log₂ s−2 log₂ log₂ s⌋`. Por la cota de síntesis de Lupanov, toda función de j bits tiene un circuito de tamaño `(1+o(1))2^j/j` sobre la base indicada.

Tomar `m=⌊(1−δ)sj/2^j⌋`. Usar j variables para una entrada x y `⌈log₂ m⌉` para un selector y. Caben en n−1 variables porque `j=log₂ s−O(log log s)` y `m=O((log s)³)`. Para cada tupla de m funciones arbitrarias `g_i(x)`, construir la función que devuelve `g_i(x)` cuando y codifica i y cero en los demás casos. Los circuitos de las g_i cuestan en total a lo sumo `(1+o(1))m 2^j/j`. Los selectores y la combinación cuestan `O(m log m)=o(s)` puertas. Para s suficientemente grande el total no supera s.

Las tuplas distintas dan funciones distintas. Su número es `2^(m 2^j)` y `m 2^j ≥ (1−δ)sj−2^j`. Como j∼log₂ s y δ es arbitraria, se obtiene la cota inferior anunciada.

Sea G=S_{n−1}(s). Para cada g∈G, el par (g,g) es positivo porque se puede ignorar la primera variable. La matriz de respuestas restringida a G×G tiene a lo sumo |S_n(s)| unos, ya que cada par determina una tabla distinta. Si un protocolo agrupa las filas en R mensajes, cada grupo de tamaño c obliga a aceptar sus c² pares internos, por la diagonal y la igualdad de filas. Así `Σ c² ≤ |S_n(s)|` y, por Cauchy–Schwarz, `R ≥ |G|²/|S_n(s)|`. Tomar logaritmos y aplicar ambos conteos da `log₂ R ≥ (1−o(1))s log₂ s`.

## Consecuencia y límites

La cota de comunicación de [05](05-magnificacion-y-comunicacion.md) se ajusta al término principal para este corte. Una prueba de magnificación debe explotar restricciones de tiempo o movimiento que el protocolo permite ignorar. La cota inferior no se extiende aquí a comunicación aleatorizada ni a otros órdenes de lectura.

Un algoritmo determinista de una pasada en ese orden debe conservar al menos `(1−o(1))s log₂ s` bits de estado al llegar a la mitad. De lo contrario, Alice podría enviar ese estado a Bob para completar la ejecución. Esto sigue siendo compatible con espacio polinómico en s, como en [07](07-flujo-bajo-p-igual-np.md). No contradice el algoritmo condicional ni prueba la separación buscada.

## Fuente y comprobación

La síntesis usada es el teorema de Lupanov sobre circuitos booleanos generales. Una exposición de la base AND, OR y NOT aparece en [Boolean Circuits, Carnegie Mellon](https://deeplearning.cs.cmu.edu/S26/documents/readings/booleancircuits_shannonproof.pdf), teorema 13. La aplicación al protocolo es la derivación anterior.

```bash
python -B research/mcsp_communication_check.py
```

El script enumera ejemplos pequeños y verifica las desigualdades de la matriz. La cota asintótica usa Lupanov y la prueba de conteo.
