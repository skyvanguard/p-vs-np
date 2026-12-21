# Investigación 45 — Muestreo de circuitos simétricos uniformes

## Deducción para una clase restringida

Para cada profundidad constante `d`, considerar circuitos con una puerta simétrica en la salida y un circuito `AC⁰` de profundidad a lo sumo `d` debajo. La puerta superior puede especificarse mediante su tabla sobre el número de entradas iguales a uno. La clase es polinómicamente simulable.

La combinación del teorema 3 de Servedio y Tan con el teorema 21 de Santhanam da el siguiente objetivo alcanzado para esta clase restringida. Para cada `d`, NP no está contenido en los lenguajes con circuitos de esta forma, de tamaño polinómico y uniformidad LOGTIME. Se usa la noción de uniformidad y de simulación del teorema 21. Esta deducción no separa P de NP ni cubre `ACC⁰` general.

## Construcción del muestreador

Sea `n` la longitud de la asignación y `u=⌈log₂ n⌉`. Tomar `S=2^{⌈u^{3/2}⌉}`, `a=⌈A·u^{3/4}⌉` y `q=2^a`, con `A` una constante entera suficientemente grande. Servedio y Tan construyen una función `H` computable en tiempo polinómico en su longitud `q`. Para una constante absoluta `τ>0` y cualquier profundidad fija, su acuerdo con circuitos `SYM∘AC⁰` de tamaño hasta `q^{τ log₂ q}` es como máximo `1/2+exp(−Ω(q^{0.499}))` para `q` suficientemente grande.

Construir sobre `GF(q)` una familia conceptual de `S` conjuntos. Poner `h=⌈log_q S⌉` y asociar a cada índice un polinomio distinto de grado menor que `h`, mediante sus dígitos en base `q`. El conjunto correspondiente contiene los pares `(z,p(z))` para `z∈GF(q)`. Tiene `q` elementos en un universo de `q²`. Dos conjuntos comparten a lo sumo `h−1` pares por la cota de raíces de un polinomio no nulo. El muestreador solo construye los primeros `n` conjuntos.

Elegir `q²` bits uniformes y aplicar `H` a los `q` bits de cada conjunto, en orden fijo. Emitir los primeros `n` resultados. El generador conceptual completo produce `S` bits. La transformación de Nisan y Wigderson convierte la cota de correlación de `H` en una garantía de error de muestreo para circuitos de tamaño `S`. En la reconstrucción, las salidas anteriores restringidas a una intersección se expresan mediante DNF de a lo sumo `2^{h−1}` términos. El tamaño resultante es a lo sumo `S·2^{h+O(log(h+2))}` y la profundidad adicional es constante. El tipo de puerta superior se conserva.

Aquí `h=O(u^{3/4})` y `log₂ S=O(u^{3/2})`. Basta escoger `A` con `τ A²>2` para que el tamaño reconstruido sea menor que `q^{τ log₂ q}`. Además `exp(−Ω(q^{0.499}))<1/(3S)` para `n` grande. El teorema de Nisan y Wigderson da error a lo sumo `1/3` frente a circuitos de tamaño `S` del tipo indicado. La salida truncada conserva la garantía para cualquier circuito de `n` entradas y tamaño polinómico, extendido con entradas sin uso.

Se tiene `q=n^{o(1)}`. Encontrar un polinomio irreducible por búsqueda y construir los primeros `n` conjuntos cuesta tiempo polinómico en `n` y `q`. Evaluar `H` en cada conjunto también cuesta tiempo polinómico en `n`. El algoritmo ignora la descripción del circuito recibido y tiene un exponente temporal independiente de su tamaño.

Si el circuito acepta al menos `2/3` de las asignaciones, alguna salida del generador lo satisface. Esa asignación tiene probabilidad al menos `2^{−q²}`, superior a `n^k/2^n` para cada `k` fijo y `n` suficientemente grande. Esto cumple el requisito de muestreo de Santhanam. Aplicar su teorema 21 da la consecuencia indicada.

## Límites y comprobación

La prueba usa resultados externos sobre correlación y magnificación uniforme. No están formalizados aquí. La simulación de `ACC⁰` por circuitos simétricos con conjunciones puede requerir tamaño `exp((log n)^{O_d(1)})`, que puede superar `S`. Extender el argumento exige controlar ese costo o mejorar el generador. Incluso separar NP de esta clase uniforme restringida no resolvería P vs NP.

Fuentes primarias — [Servedio y Tan, *Luby–Veličković–Wigderson revisited*, teoremas 3 y 11](https://arxiv.org/abs/1803.04553), y [Santhanam, *An Algorithmic Approach to Uniform Lower Bounds*, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35). La construcción del diseño se comprueba en campos pequeños con `python -B research/nw_design_check.py`. El script no implementa `H` ni verifica las cotas asintóticas.
