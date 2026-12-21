# Investigación 52 — Funciones de varios polinomios binarios

## Resultado

Fijar una constante entera `c ≥ 1`. Sea `u = ⌊log₂ n⌋`, `K = c·u` y `D = max(1, u − 3⌈log₂(u+1)⌉)`. Existe un muestreador explícito de tiempo polinómico que cambia la probabilidad de aceptación en a lo sumo `1/8` para cualquier función booleana de hasta `K` polinomios de grado a lo sumo `D` sobre `F₂`.

La familia incluye funciones arbitrarias de `O(log n)` puertas `MOD 2^r` aplicadas a conjunciones cuando `r` es fijo y `w·2^(r−1) ≤ D`, con `w` la aridad máxima. También admite polinomios binarios generales, sin restringir su número de monomios.

Si una función de la familia acepta al menos dos tercios de las entradas, alguna salida satisfactoria tiene masa al menos `2^(−s)`, donde `s = o(n)` es la longitud de semilla. Para circuitos de tamaño polinómico de esta forma, la aplicación del teorema 21 de Santhanam excluye que NP tenga circuitos LOGTIME-uniformes de la clase correspondiente.

## Construcción y prueba

Escribir `P(x) = (P₁(x),…,P_K(x))`, rellenando con ceros si hace falta. Cada carácter de Fourier de `P` es el signo de un XOR de polinomios y tiene grado a lo sumo `D` en su exponente. Para cualquier función de signo `g` de los `K` bits, la suma de los valores absolutos de sus coeficientes de Fourier es a lo sumo `2^K`.

Elegir el menor `m = 2·3^j` con `m ≥ ⌈log₂(n−1)⌉ + (6+K)·2^(D−1)`. La distribución de la nota 48 con `D` copias independientes tiene sesgo básico `α ≤ 2^(−(6+K)·2^(D−1))`. El teorema 2 de Viola limita el error de signo de cada carácter a `16·α^(1/2^(D−1)) ≤ 2^(−K−2)`. La expansión de Fourier limita el error de signo de `g(P)` a `1/4`, y el error de aceptación a `1/8`.

La semilla tiene `s = 2Dm = O(D log n + D(K+1)2^D)` bits. Como `2^D ≤ n/(u+1)^3` para `n` suficientemente grande, `s = O_c(n/log n) = o(n)`. La construcción del campo y cada salida se calculan en tiempo polinómico en `n` para `c` fijo. El algoritmo ignora la descripción del circuito. Una salida satisfactoria tiene masa superior a `n^k/2^n` para cada `k` fijo y `n` grande.

Para la aplicación a `MOD 2^r`, la nota 49 representa cada dígito del conteo mediante un polinomio de grado a lo sumo `w·2^(r−1)`. Se reserva una salida polinómica por dígito, ajustando `c` para cubrir el número de puertas.

## Comprobación y límites

`python -B research/joint_polynomial_sampler_check.py` comprueba la identidad de Walsh en todas las tablas de tres bits y verifica parámetros y salidas pequeñas. `joint_polynomial_sampler.py` reutiliza el generador explícito de la nota 48. La cota general depende del teorema de Viola y no está formalizada en Lean.

La cantidad de polinomios queda limitada a `O(log n)` en esta construcción. Para un número polinómico de puertas, la pérdida de Fourier puede hacer inviable la semilla. La clase `ACC⁰` general y P vs NP siguen abiertos.

Fuentes primarias — [Viola, teorema 2](https://www.khoury.northeastern.edu/home/viola/papers/d.pdf) y [Santhanam, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35).
