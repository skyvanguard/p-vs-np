# Investigación 24 — Una obstrucción con oráculo para la adivinación efectiva

## Enunciado

Existe un oráculo `A` tal que `DTIMEᴬ(n²)` no está contenido en `NTIMEᴬ(n)`. En particular, la inclusión suficiente de [23](23-adivinacion-efectiva.md) falla para ese oráculo incluso si se permite un número ilimitado de elecciones en tiempo lineal. Esta es una construcción relativizada y no decide la inclusión sin oráculo.

Usamos máquinas multitape con una cinta de consulta. Una transición de consulta obtiene el bit del oráculo y deja intactos la cinta y el cabezal. Fijamos una codificación inyectiva `e(n,i)` de pares con `0≤i<n²`, de longitud `O(log n)`, que contiene un prefijo autodelimitado para `n` y un índice binario de ancho fijo para ese `n`.

## Construcción

Para un oráculo `A`, definir `Lᴬ` sobre entradas unarias `1ⁿ`, con `n≥2`, mediante la condición de que el XOR de `A(e(n,i))` para `0≤i<n²` sea uno. Rechazar las demás entradas. Una máquina determinista consulta los `n²` bits y acumula su paridad. El índice se incrementa con un contador binario de costo amortizado constante, regresando el cabezal al bit menos significativo. Dos bucles sobre la entrada y una copia de ella cuentan las consultas. Preparar el prefijo y el ancho cuesta tiempo polilogarítmico adicional tras contar `n` en binario. El tiempo total es `O(n²)`.

Enumerar las máquinas no deterministas con relojes `Cn` para constantes enteras `C`. En cada etapa hay un oráculo parcial finito ya fijado. Elegir `n` suficientemente grande para que el bloque `Bₙ={e(n,i)}` no intersecte las posiciones fijadas y `n²>Cn`.

Si existe una extensión del oráculo parcial y una trayectoria aceptante de la máquina sobre `1ⁿ` dentro del reloj, fijar las respuestas de esa trayectoria. Queda al menos un bit libre en `Bₙ`. Completar el bloque con paridad cero. La máquina acepta y `1ⁿ` queda fuera de `Lᴬ`.

Si no existe tal extensión con trayectoria aceptante, fijar el bloque con paridad uno. Ninguna extensión posterior puede hacer que la máquina acepte dentro del reloj. Entonces `1ⁿ` pertenece a `Lᴬ`.

Tras todas las etapas, extender los bits aún libres arbitrariamente. Cada máquina de tiempo lineal tiene algún reloj en la enumeración y falla en su entrada elegida. La existencia de las extensiones en cada etapa solo involucra trayectorias y consultas finitas.

## Consecuencia para la búsqueda

Un argumento que sustituya las transiciones de la máquina por consultas opacas y pretenda obtener la misma aceleración para todo oráculo no puede demostrar el criterio de [23]. Una simulación que aproveche la estructura explícita del código de la máquina sigue abierta a investigación. La construcción tampoco impide otros criterios de separación de P y NP.
