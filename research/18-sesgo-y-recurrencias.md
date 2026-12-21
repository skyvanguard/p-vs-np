# Investigación 18 — Sesgo pequeño y recurrencias lineales

## Una distribución con circuitos pequeños

Sea N=2ⁿ y F=GF(2ᵐ), con m≥n. Elegir a,b∈F uniformes e independientes y fijar una forma lineal no nula ℓ:F→F₂. Generar la tabla `yᵢ=ℓ(a·bⁱ)` para `0≤i<N`, con b⁰=1.

Para cualquier conjunto no vacío I de posiciones, la paridad de sus bits tiene sesgo a lo sumo `(N−1)/2ᵐ`. En efecto, `Q(z)=Σ_{i∈I} zⁱ` es un polinomio no nulo de grado ≤N−1. Si Q(b)≠0, variar a hace `ℓ(aQ(b))` uniforme. La esperanza de su signo es la probabilidad de que Q(b)=0, acotada por el número de raíces dividido entre 2ᵐ.

Para error ε constante basta `m=n+⌈log₂(1/ε)⌉`. Cada tabla tiene un circuito de tamaño polinómico en n. Con a y b fijados, calcular bⁱ mediante exponenciación binaria usa O(n) multiplicaciones de elementos de m bits. Una multiplicación de campo admite circuitos booleanos de tamaño O(m²) con una representación polinómica fija. Así, el tamaño es O(nm²), muy inferior a `2^(µn)` para cualquier µ>0 fijo.

## Un distinguidor rápido

Pese al sesgo pequeño, una máquina con una cinta de trabajo distingue la distribución en tiempo `N·poly(n)`. Cada secuencia satisface una recurrencia lineal binaria de orden a lo sumo m, por el polinomio mínimo de b sobre F₂. Se puede escribir una recurrencia de orden m añadiendo coeficientes cero.

Para N≥2m, leer los primeros 2m bits y resolver por eliminación el sistema que exige la recurrencia en las primeras m ventanas de longitud m+1. Si no hay solución, rechazar. En otro caso elegir cualquier solución y verificarla en las ventanas restantes durante la lectura. Si la tabla fue generada, toda solución del sistema inicial sirve. Para verlo, los errores de predicción de la recurrencia elegida son combinaciones lineales de desplazamientos de la secuencia verdadera. También satisfacen su recurrencia de orden m. Como sus primeros m valores son cero, todos los siguientes son cero.

Una tabla uniforme satisface alguna recurrencia de orden m con probabilidad a lo sumo `2^(2m−N)`. Hay 2ᵐ elecciones de coeficientes y 2ᵐ prefijos iniciales, y cada par determina como máximo una tabla. Para m=n+O(1) la probabilidad es despreciable. La eliminación y cada comprobación usan tiempo polinómico en m sobre una cinta de trabajo.

## Consecuencia

Fingir aleatoriedad frente a todas las paridades individuales permite circuitos muy pequeños, pero esta familia falla frente a una prueba temporal sencilla. Para la ruta de [06](06-una-cinta-y-umbrales.md), hace falta una distribución de tablas pequeñas que resista el modelo completo. Esta construcción no demuestra una cota inferior para MCSP.

## Comprobación finita

```bash
python -B research/mcsp_recurrence_check.py
```

El script enumera los sesgos para un campo pequeño y prueba el detector de recurrencias con muestras mayores. El argumento de raíces y la prueba de recurrencia justifican las cotas generales.
