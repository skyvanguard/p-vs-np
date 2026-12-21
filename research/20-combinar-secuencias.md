# Investigación 20 — Una combinación menos dispersa

## Construcción candidata

Usar los parámetros de [19](19-productos-y-complejidad-lineal.md), ahora con `d=⌊log_m(N/8)⌋` y m primo entre 4n y 8n. Elegir independientemente aⱼ,bⱼ uniformes no nulos en F para `0≤j≤d`. Elegir además una función booleana G uniforme entre las de d bits cuya tabla tiene paridad impar. Definir

`Y(t)=X₀(t) XOR G(X₁(t),…,X_d(t))`, con `Xⱼ(t)=ℓ(aⱼ bⱼᵗ)`.

Cada tabla tiene circuitos de tamaño `O((d+1)n m² + d·2ᵈ)` usando una expansión directa de G. Como `d=O(n/log n)`, este tamaño es `2^o(n)` y queda por debajo de `2^(µn)` para cualquier µ>0 fijo y n suficientemente grande.

## Sesgo y consultas pequeñas

La cota de sesgo de [19](19-productos-y-complejidad-lineal.md) sigue válida por la independencia de X₀. Para cualquier conjunto fijo de T<2ᵈ posiciones distintas, la distancia estadística a T bits uniformes es a lo sumo

`binom(T,2)·(1/2 + N/(2ᵐ−1))ᵈ`.

Para demostrarlo, sean `Z_t=(X₁(t),…,X_d(t))`. Para t<u, la igualdad en una coordenada tiene probabilidad a lo sumo `1/2+N/(2ᵐ−1)`. En efecto, salvo cuando `bⱼ^(u−t)=1`, el coeficiente de aⱼ en la diferencia es no nulo. La excepción tiene probabilidad a lo sumo `(u−t)/(2ᵐ−1)` por la cota de raíces. La independencia entre j y la unión sobre pares acotan las colisiones de Z.

Si los Z son distintos, las T evaluaciones de G son uniformes e independientes. La única condición sobre su tabla es una ecuación de paridad y queda al menos una entrada libre fuera de las T consultadas. XOR con X₀ conserva esa distribución. Para T polinómico en n, la cota tiende a cero.

## Complejidad lineal

La forma algebraica de G contiene el monomio de grado d porque su tabla tiene paridad impar. Cada monomio de soporte S se expande, al sustituir las trazas, en `m^|S|` exponenciales. Considerar todos los productos posibles de conjugados, eligiendo para cada j omitirlo o escoger uno de m conjugados. Hay `W=(m+1)^d` posibilidades.

Dos elecciones distintas producen el mismo valor con probabilidad a lo sumo `1/(2ᵐ−1)`. Condicionar en los otros bⱼ deja una potencia de bⱼ con exponente coprimo con `2ᵐ−1`: si hay dos conjugados distintos, se usa que m es primo y `gcd(2^h−1,2^m−1)=1` para `0<h<m`. Por unión, las colisiones entre los W productos, los m conjugados de b₀ y entre estos últimos tienen probabilidad a lo sumo `(W²+mW+1)/(2ᵐ−1)`.

Sin colisiones, las R raíces presentes en Y son distintas y sus coeficientes son no nulos. Se tiene `mᵈ ≤ R ≤ W+m`, con `mᵈ>N/(8m)` y `W≤(1+o(1))N/8`. La matriz de Hankel de orden R es invertible por la factorización de Vandermonde de [19](19-productos-y-complejidad-lineal.md). Sus `2R−1` bits caben en N para n grande. Así, con alta probabilidad, el prefijo tiene complejidad lineal al menos `Ω(N/n)`.

## Alcance

La construcción corrige la dispersión del producto AND de [19](19-productos-y-complejidad-lineal.md). Tiene sesgo pequeño, alta complejidad lineal y proyecciones de tamaño polinómico cercanas a uniformes. Estas propiedades no prueban que engañe a una máquina de una cinta en tiempo `N^1.01`. Una prueba podría explotar relaciones que involucren muchas posiciones o la estructura de los factores. Tampoco se ha obtenido una cota de tiempo para MCSP.

## Comprobación finita

```bash
python -B research/mcsp_combination_check.py
```

El script contrasta la complejidad lineal calculada por Berlekamp–Massey con el número de raíces distintas en ejemplos pequeños.
