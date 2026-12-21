# Investigación 07 — Un algoritmo de flujo bajo P = NP

## Construcción condicional

La magnificación de McKay, Murray y Williams relaciona cotas de algoritmos de flujo para MCSP con P ≠ NP. La siguiente construcción explica una dirección de la conexión bajo una convención simple. No sustituye la comprobación de los modelos exactos del teorema publicado.

Sea N=2^ℓ la longitud de la tabla, con ℓ y el límite s≥ℓ conocidos antes de leerla. Se permiten constantes como entradas y circuitos booleanos de tamaño a lo sumo s. Su descripción ocupa O(s log(ℓ+s)) bits con una codificación fija.

Bajo P=NP, existe un algoritmo determinista que lee la tabla una sola vez, usando espacio y tiempo de actualización polinómicos en s y ℓ.

1. Para cada bloque completo de longitud potencia de dos, guardar un circuito de tamaño ≤s que coincida con la tabla en ese bloque. Los bloques se organizan como un contador binario de segmentos contiguos alineados.
2. Una entrada individual se resume con el circuito constante correspondiente. Cuando dos bloques adyacentes del mismo tamaño están completos, intentar fusionarlos en un solo circuito de tamaño ≤s.
3. Dados los resúmenes C₀ y C₁ y los límites de los intervalos, buscar un circuito C de tamaño ≤s que coincida con C₀ en el primer intervalo y con C₁ en el segundo. La pregunta de existencia, incluso fijando un prefijo de la descripción de C, está en Σ₂^P. Se adivina C y se cuantifica sobre entradas de ℓ bits para verificar la coincidencia. Se usa s en representación unaria o se reserva espacio explícito polinómico en s.
4. Si P=NP, entonces Σ₂^P=P. Un decisor polinómico permite recuperar el circuito bit a bit mediante consultas de prefijo. Si no existe, rechazar. Si existe, guardar el resumen nuevo y descartar los anteriores.
5. Al terminar, aceptar si se obtuvo un resumen del bloque completo. Para la versión de búsqueda, emitir también la descripción del resumen final.

**Corrección.** Por inducción, cada resumen coincide con todos los bits del bloque que representa. Si hay un circuito global válido, este sirve de candidato para cada fusión, cualquiera que sea la elección previa de resúmenes. Si una fusión falla, no existe circuito global válido. El resumen final, cuando existe, computa toda la tabla.

**Recursos.** Hay a lo sumo ℓ+1 resúmenes vivos y a lo sumo ℓ fusiones por bit recibido. Los circuitos, los intervalos y las consultas ocupan espacio polinómico en s y ℓ. Cada fusión requiere tiempo polinómico bajo la hipótesis anterior. El costo por bit queda acotado por un polinomio en s y ℓ. La lectura del flujo completo sigue costando al menos N pasos.

## Comprobación finita

```bash
python -B research/mcsp_stream_merge_check.py
```

El script prueba todas las tablas de tres variables para límites de cero a tres puertas. Sustituye la búsqueda de fusión por enumeración exhaustiva de tablas alcanzables. Los 1.024 casos coincidieron con la pertenencia directa. Esta prueba finita no demuestra la cota temporal condicional.

## Trabajo pendiente

Comparar la construcción con la definición publicada de actualización, uniformidad, entrada y familia de umbrales. Para obtener P ≠ NP mediante magnificación habría que demostrar la cota inferior correspondiente para algún umbral admisible. La construcción anterior solo explica por qué P=NP daría un algoritmo eficiente en este modelo.

Fuentes: McKay, Murray y Williams, [*Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes*](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf), teoremas 1.2 y 1.3. El teorema 1.3 usa la versión de búsqueda y un oráculo A de PH. La construcción anterior cubre el caso sin oráculo. Véase también [Modanese](https://arxiv.org/abs/2007.12048) y [Cheraghchi et al.](https://doi.org/10.4230/LIPIcs.STACS.2021.23).
