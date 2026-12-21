# Investigación 12 — Consultas a la tabla y frontera de MCSP

## Cota para consultas de bits

Sea N=2ⁿ y S el conjunto de tablas de N bits de funciones con circuitos de a lo sumo s puertas AND, OR y NOT, con variables y constantes disponibles. En el modelo de consultas, un algoritmo recibe acceso a bits individuales de una tabla y debe decidir su pertenencia a S.

**Lema.** Si S no está vacío, existe una tabla f∈S con al menos N−log₂|S| posiciones cuya inversión produce una tabla fuera de S.

En el hipercubo de N dimensiones, sea E(S) el número de aristas internas de S. La desigualdad de aristas da 2E(S) ≤ |S| log₂|S|. Por tanto, el número medio de vecinos externos es N−2E(S)/|S| ≥ N−log₂|S|. Alguna tabla alcanza al menos esa media.

Para justificar la desigualdad de aristas, dividir S según el último bit en conjuntos de tamaños a y b. Por inducción, las aristas dentro de las mitades son a lo sumo (a log₂a+b log₂b)/2. Entre mitades hay a lo sumo min(a,b) aristas. La cota resulta de H₂(p)≥2 min(p,1−p), con p=a/(a+b), por concavidad de la entropía binaria y simetría. Se toma 0 log₂0=0.

Un decisor determinista correcto debe consultar cada posición sensible en esa tabla. Para error bilateral ε<1/2, acoplar dos ejecuciones con la misma aleatoriedad sobre tablas vecinas. La probabilidad de consultar la posición distinta debe ser al menos 1−2ε. Sumando sobre las posiciones sensibles, el número esperado de consultas en f es al menos (1−2ε)(N−log₂|S|).

## Aplicación al tamaño de circuito

Con M=n+s+2, una cota para |S| es M(3M²)^s. Se pueden rellenar circuitos cortos con puertas redundantes y elegir una salida entre los cables disponibles. Para s=⌊2^{αn}⌋ y 0<α<1, log₂|S|=O(n·2^{αn})=o(N). Se obtiene una cota de N−o(N) consultas deterministas en el peor caso y de (1−2ε)(N−o(N)) consultas esperadas aleatorizadas.

## Límite y siguiente objetivo

Esta cota permite consultar bits en cualquier orden y con cálculo interno gratuito. No implica tiempo superlineal en N. En particular, una máquina de una cinta puede leer N bits en tiempo lineal y dedicar después tiempo al cálculo. Para la magnificación de [06](06-una-cinta-y-umbrales.md) aún falta una cota de tiempo en el modelo y umbral publicados.

Una dirección verificable consiste en estudiar el costo de mover o reutilizar la información de la frontera bajo restricciones de cinta. Cualquier argumento debe contar movimientos o cruces adicionales y conservar el umbral pequeño requerido.

## Comprobación finita

```bash
python -B research/mcsp_boundary_check.py
```

El script enumera conjuntos pequeños y comprueba la desigualdad de aristas y la sensibilidad media. La demostración anterior cubre el caso general.
