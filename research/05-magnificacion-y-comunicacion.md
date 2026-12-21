# Investigación 05 — Magnificación y un límite de comunicación

## Una ruta condicional hacia P ≠ NP

Augusto Modanese estudia autómatas celulares con capacidad de eliminar celdas (SCA). Su teorema 3 conecta cotas para versiones por bloques de MCSP con P ≠ NP. MCSP pregunta si una tabla de verdad tiene un circuito de tamaño como máximo s.

En el artículo, bajo P = NP, el teorema 24 construye simulaciones SCA eficientes para una presentación por bloques, con parámetros de relleno y tamaño específicos. La contraposición da el teorema 3. La hipótesis de cota inferior debe respetar los cuantificadores sobre las funciones polinómicas y los tamaños de bloque. Consultar los enunciados originales antes de reutilizarla.

Este resultado apunta a P ≠ NP de forma directa. No aporta la cota inferior necesaria. El autor explica por qué la técnica de comunicación que funciona para entradas arbitrarias no basta para la variante con circuitos pequeños.

## Una cota superior que descarta un argumento ingenuo

Fijar ℓ variables, una base de tres puertas binarias o unarias (AND, OR, NOT) y un límite s ≥ 1. Una descripción con s puertas elige para cada puerta su tipo y dos fuentes anteriores entre entradas, constantes y puertas. Se puede rellenar un circuito más pequeño con puertas no utilizadas. El número de descripciones es como máximo

`B = (ℓ+s+2) · [3(ℓ+s+2)^2]^s`.

El número de tablas calculables es a lo sumo B. Dividir una tabla de longitud N=2^ℓ en un prefijo y un sufijo públicos. Alice recibe el prefijo y Bob el sufijo. Ambos tienen recursos computacionales locales ilimitados y conocen ℓ y s.

**Protocolo determinista de un mensaje para MCSP.** Alice enumera las tablas de circuitos de tamaño ≤ s. Si ninguna tiene su prefijo, envía un símbolo de rechazo. En otro caso envía el índice de su prefijo en la lista ordenada de prefijos distintos que aparecen en esas tablas. Bob reconstruye el prefijo y comprueba si la tabla completa aparece en la lista. El mensaje requiere como máximo techo(log₂(B+1)) bits.

En particular, la comunicación es O(s log(ℓ+s)) bits. Esta cota vale para cualquier punto de corte. No mide tiempo local y por sí sola no proporciona un algoritmo SCA rápido. Una demostración que busque una cota de comunicación superpolinómica en s para esta partición no puede funcionar en general.

**Contraste con indexación.** Si Alice tiene una cadena arbitraria de N bits y Bob un índice, un protocolo determinista de un mensaje necesita N bits. Dos cadenas distintas deben producir mensajes distintos porque existe un índice donde difieren. Si se promete que la cadena es la tabla de un circuito pequeño, Alice puede enviar una descripción del circuito y la cota baja a O(s log(ℓ+s)). Esta promesa cambia la premisa crucial de la prueba de conteo.

## Trabajo sugerido

1. Extraer la definición exacta de SCA, la presentación por bloques y las hipótesis de los teoremas 3 y 24.
2. Formalizar el conteo de descripciones y el protocolo de un mensaje como control negativo para técnicas de comunicación.
3. Investigar qué restricción temporal o espacial de SCA no captura el protocolo, que permite cálculo local ilimitado. Buscar un argumento que aproveche esa restricción y verificar si resiste el relleno exigido por el teorema 3.
4. Registrar cualquier nueva cota con sus parámetros y compararla con la cota polinómica requerida. Una cota para entradas arbitrarias de indexación no cumple la hipótesis.

## Otra línea de magnificación

Atserias y Müller, en el teorema 9 de su trabajo de 2025, conectan cotas para aproximar lenguajes NP muy dispersos con cotas de tamaño fijo polinómico para fórmulas. La conclusión es sobre fórmulas, no sobre todos los algoritmos polinómicos. Conviene distinguirla del resultado de Modanese antes de seleccionar un objetivo.

## Fuentes

- A. Modanese, [Lower Bounds and Hardness Magnification for Sublinear-Time Shrinking Cellular Automata](https://logic.pdmi.ras.ru/csr2021/sites/logic.pdmi.ras.ru.csr2021/files/Augusto-Modanese/index.pdf), teoremas 3, 5 y 24 y sección 6.
- A. Atserias y M. Müller, [Simple general magnification of circuit lower bounds](https://arxiv.org/html/2503.24061), teorema 9.
- El protocolo de comunicación se deriva aquí por conteo de descripciones. No se afirma novedad.
