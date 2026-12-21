# Investigación 02 — Un puente condicional hacia cotas de circuitos

## Resultado conocido

[TEOREMA] Si P = NP, entonces EXP no está contenido en P/poly. Williams atribuye este resultado a Meyer en su encuesta, teorema 5.5. Es una implicación condicional, no una separación de P y NP.

## Demostración esquemática

Fijar una base booleana finita de fan-in dos. Para n bits de entrada, hay N = 2^n posibles entradas. Los circuitos con a lo sumo s = piso(√N) puertas admiten descripciones de O(s log(n+s)) bits, salvo detalles de codificación de entradas y salida. El número de circuitos es menor que 2^N para n suficientemente grande. Por conteo existe una tabla de verdad de N bits que no calcula ninguno de esos circuitos.

Considerar el problema de decisión que recibe N, n y un prefijo explícito de una tabla de longitud N y pregunta si existe una extensión cuya función no sea calculable por un circuito de tamaño ≤ s. Se puede rechazar si N ≠ 2^n o el prefijo es inválido. La propiedad de existencia está en Σ₂^P respecto de la longitud de la entrada explícita, pues se adivina la tabla y se cuantifica sobre circuitos de descripción polinómica en N. El predicado que compara un circuito con la tabla es polinómico en N.

Si P = NP, entonces PH = P. El problema de extensión se decide en tiempo polinómico en N. Consultándolo para cada bit, se construye la primera tabla válida en orden lexicográfico en tiempo polinómico en N. Para una entrada x de longitud n, generar esa tabla y devolver el bit indexado por x cuesta 2^{O(n)}. En longitudes pequeñas donde no exista la tabla requerida, definir una salida fija. Así se obtiene un lenguaje de EXP sin circuitos de tamaño polinómico, porque 2^{n/2} supera cualquier polinomio para n grande.

## Valor y limitación

Esta construcción muestra cómo una hipótesis de facilidad permitiría encontrar objetos difíciles mediante búsqueda. No produce por sí sola una cota para SAT o NP. Probar EXP ⊆ P/poly refutaría P = NP por contraposición, pero esa inclusión es una hipótesis muy fuerte y generalmente se espera falsa. Tampoco se puede invertir la implicación. Conviene estudiar este argumento como control de cuantificadores y como ejemplo de diagonalización asistida por búsqueda.

## Trabajo verificable

1. Formalizar el conteo de circuitos con una codificación concreta y probar que el número de tablas supera al de circuitos para n grande.
2. Especificar el lenguaje de extensión de prefijos y sus cuantificadores.
3. Demostrar la construcción lexicográfica bajo la hipótesis de un decisor polinómico para ese lenguaje.
4. Separar el costo polinómico en N del costo exponencial en n.

## Otra línea algorítmica

El método de Williams conecta algoritmos SAT mejorados para clases de circuitos restringidas con cotas no uniformes para clases mayores como NEXP. La encuesta, teoremas 5.6 y 5.7, explica que una mejora del tipo O(2^n/n^c) para C-SAT en circuitos de n entradas y tamaño n^k, con cuantificadores adecuados sobre k y condiciones sobre C, implica una separación de NEXP frente a C. Las condiciones sobre la clase y la simulación son esenciales. NEXP ⊄ ACC⁰ no implica P ≠ NP.

Para explorar esta ruta, estudiar primero una clase cerrada bajo las operaciones exigidas en la demostración. Registrar tamaño, profundidad, base y modelo uniforme o no uniforme. Un algoritmo para fórmulas de profundidad fija no se convierte directamente en un algoritmo para circuitos generales.

## Fuente

R. Williams, [Algorithms for Circuits and Circuits for Algorithms](https://people.csail.mit.edu/rrw/ICM-survey.pdf), sección 5, teoremas 5.5–5.7. El desarrollo anterior explica el caso condicional con una codificación de circuitos estándar.
