# Investigación 16 — Listas de soporte pequeño y MCSP

## Una reducción con promesa

Sea m=2ᵃ, k la menor potencia de dos mayor o igual que a, y N=mk. Interpretar una lista de m palabras de k bits como la tabla de una función de `a+log₂ k` variables. Fijar 0<γ<1 y r=⌊m^γ⌋.

Si la lista contiene a lo sumo r palabras distintas, su tabla tiene un circuito AND, OR, NOT de tamaño `(γ+o(1))m`. Asignar a cada palabra un índice de `b=⌈log₂ r⌉` bits. Cada bit del índice es una función de a variables. Por Lupanov, sus b circuitos cuestan a lo sumo `b(1+o(1))2ᵃ/a = (γ+o(1))m` puertas. Cada bit de la palabra del diccionario es una función de b variables. Los k circuitos correspondientes cuestan `O(k·2ᵇ/b)=O(m^γ)` puertas. Un multiplexor de k salidas selecciona el bit solicitado con O(k) puertas adicionales.

En cambio, si las m palabras se eligen uniformemente sin reemplazo entre las de k bits, la tabla tiene tamaño mayor que `⌊(γ+η)m⌋` con probabilidad `1−2^(−Ω(ma))` para cualquier constante 0<η<1−γ. Hay `(2ᵏ)ₘ` listas distintas posibles y `log₂((2ᵏ)ₘ) ≥ mk−O(m) ≥ ma−O(m)`. La investigación [14](14-comunicacion-lupanov.md) acota el logaritmo del número de tablas de tamaño ≤s por `s log₂ s+O(s)` para estos parámetros. Con `s=⌊(γ+η)m⌋`, la fracción de tablas pequeñas es exponencialmente baja.

Así, un decisor exacto de MCSP distinguiría todas las listas de soporte ≤r de listas distintas aleatorias, salvo una probabilidad exponencialmente pequeña de error en la segunda distribución. Se usa [la síntesis de Lupanov](https://deeplearning.cs.cmu.edu/S26/documents/readings/booleancircuits_shannonproof.pdf) para el tamaño de los circuitos.

## Por qué esta reducción aún no alcanza el umbral

La transformación conserva toda la información de la lista. Hay al menos `rᵐ` listas con soporte ≤r, tomando palabras de un diccionario fijo. Cualquier codificación inyectiva de todas ellas como tablas de n=O(log m) variables con circuitos de tamaño ≤s, cuando s=O(m), debe satisfacer `s≥(γ−o(1))m` por el conteo de [14](14-comunicacion-lupanov.md).

Para hacer s aproximadamente `N^μ` con μ≤1/2 y s=Ω(m), se necesitaría `N=Ω(m²)`. Ordenar la lista original mediante intercambios adyacentes y buscar duplicados cuesta `O(m² polylog m)` en una cinta de trabajo. Esa escala no proporciona la cota `N^1.01` exigida por la magnificación de [06](06-una-cinta-y-umbrales.md). El argumento cubre codificaciones inyectivas de todas las listas positivas y no descarta reducciones que transformen la promesa de otra manera.

Además, la tarea sobre listas admite una prueba aleatorizada rápida. Elegir `h=⌈3√r⌉` posiciones independientes con reemplazo y aceptar si dos palabras muestreadas coinciden. Si el soporte tiene tamaño ≤r, la probabilidad de no observar una colisión es a lo sumo `(r)ₕ/rʰ ≤ exp(−h(h−1)/(2r))`. La distribución uniforme sobre el soporte maximiza la probabilidad de muestras distintas, por la desigualdad de medias simétricas. Si todas las palabras son distintas, el error es a lo sumo `h(h−1)/(2m)=o(1)` por repetir una posición.

En una cinta de trabajo con entrada de avance único, se pueden ordenar las posiciones muestreadas mediante intercambios adyacentes, recoger las palabras y ordenar las muestras. El costo es `O(m polylog m + h² polylog m)=m^{1+o(1)}` para γ fijo. Una posible cota determinista requeriría un argumento diferente. Esta reducción no establece una cota para MCSP.

## Comprobación finita

```bash
python -B research/mcsp_dictionary_check.py
```

El script construye circuitos pequeños por expansión de Shannon para comprobar la composición del diccionario. No implementa la síntesis asintótica de Lupanov.
