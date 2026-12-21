# Investigación 08 — Una obstrucción a transferencias locales de umbral

## Enunciado

Sea C(f) el tamaño mínimo de un circuito booleano para f, con puertas AND, OR y NOT de fan-in como máximo dos y constantes disponibles. Definir MCSP[s] como el conjunto de tablas de funciones f con C(f) ≤ s(n), donde n es el número de variables.

[TEOREMA] Fijar 0 < α < β < 1. Sean s₁(n)=⌊2^{αn}⌋ y s₂(n')=⌊2^{βn'}⌋, con n'≥n. Una transformación que produzca la tabla de g a partir de la de f mediante un circuito con acceso a f, con q puertas ordinarias y r puertas de consulta a f, no puede preservar la pertenencia de MCSP[s₁] a MCSP[s₂] para todo f si q y r están acotados por polinomios fijos en n' y n es suficientemente grande.

El modelo permite consultas adaptativas representadas como un circuito acíclico. Cada puerta de consulta recibe n bits y devuelve f de esos bits. La salida del circuito, para una entrada y de n' bits, define g(y).

## Demostración

1. Hay como máximo (n+s+2)[3(n+s+2)²]^s descripciones de circuitos de hasta s puertas. Para s=s₁(n), el logaritmo en base 2 de esta cantidad es O(n·2^{αn}), menor que 2^n para n grande. Existen 2^{2^n} funciones, por lo que alguna tiene C(f)>s₁.
2. Tomar un circuito para una función de complejidad mayor que s₁. Recorrer sus puertas en orden topológico hasta la primera cuya función h tiene C(h)>s₁. Cada entrada de esa puerta tiene complejidad a lo sumo s₁. Recomputarlas por separado y aplicar la puerta produce h con a lo sumo 2s₁+1 puertas. Así s₁<C(h)≤2s₁+1.
3. Sustituir cada puerta de consulta de la transformación por una copia de un circuito mínimo para h. La salida g tiene C(g)≤q+r·C(h)≤q+r(2s₁+1).
4. Para q,r polinómicos en n', n'≥n y β>α, esta última cantidad es menor o igual que s₂(n') para n suficientemente grande. La exponencial de tasa β domina el factor polinómico multiplicado por 2^{αn'}.
5. La entrada h es negativa para el primer umbral y la salida g es positiva para el segundo. Se contradice la preservación de respuestas.

El mismo argumento da una condición cuantitativa. Para cualquier reducción de este tipo que sí preserve todas las respuestas, se necesita

`q + r(2s₁ + 1) > s₂`.

De lo contrario, la función intermedia del paso 2 produciría un falso positivo. Por ejemplo, con n=n'=100, s₁=1024, s₂=1048576 y q=0, se necesitan al menos 512 consultas. La cota es necesaria, sin garantizar que una transformación con ese número de consultas funcione.

## Consecuencia para la investigación

El argumento descarta esta clase de transferencias locales, incluidas la repetición, el relleno con ceros y combinaciones mediante circuitos pequeños de varias consultas a f. No descarta reducciones que inspeccionen globalmente la tabla en tiempo polinómico en su longitud N=2^n. Ese tiempo puede ser exponencial en n y no corresponde a un circuito de consulta de tamaño polinómico en n.

Tampoco descarta una transformación que use muchas consultas o puertas ordinarias. Esas opciones necesitan un análisis nuevo de longitud y del tiempo de simulación para conservar los exponentes de la investigación 06.

Si n'=n, una transformación biyectiva entre todas las tablas tampoco puede preservar ambos umbrales cuando el conjunto positivo crece estrictamente. Una biyección que preserve la pertenencia en ambos sentidos exigiría igual cardinalidad de los conjuntos positivos. El paso 2 demuestra que son distintos cuando s₂ ≥ 2s₁+1 y existe una función de complejidad mayor que s₁.

## Comprobación finita

```bash
python -B research/mcsp_threshold_check.py
```

Para tres variables, el script encuentra 26 funciones de tamaño mínimo 2 y comprueba 156 permutaciones de entradas. La comprobación ilustra la preservación del tamaño bajo renombrado. La demostración general está arriba.

## Contexto

La necesidad de conectar umbrales distintos se explica en [06](06-una-cinta-y-umbrales.md). Este lema es una derivación para un modelo local concreto. No establece una separación de clases ni afirma novedad bibliográfica.
