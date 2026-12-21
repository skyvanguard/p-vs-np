# Investigación 48 — Muestreo de paridad con aridad logarítmica

## Resultado

Sea `d(n) = max(1, ⌊log₂ n⌋ − 2⌈log₂(⌊log₂ n⌋+1)⌉)`. Existe un muestreador explícito de tiempo polinómico en `n` que engaña, con error constante, a toda función polinómica de grado a lo sumo `d(n)` sobre `F₂`. En particular cubre paridades de conjunciones de hasta `d(n)` literales, sin depender del número de términos.

Si una función de esta clase acepta al menos dos tercios de las entradas, el muestreador produce alguna asignación satisfactoria fija con probabilidad al menos `n^k/2^n` para todo `k` constante y `n` suficientemente grande. Aplicando el teorema 21 de Santhanam a la clase polinómicamente simulable de circuitos de este tipo y tamaño polinómico, NP no tiene circuitos LOGTIME-uniformes de esa forma. El resultado usa el teorema externo de Viola y aún no está formalizado en Lean.

## Construcción y cotas

Para `m = 2·3^j`, usar el campo binario definido por `X^m + X^(m/2) + 1`. Es irreducible porque es el polinomio ciclotómico de orden `3^(j+1)` y el orden de 2 módulo `3^(j+1)` es `2·3^j`. Esto último se sigue por inducción de `v₃(2^(2·3^j)−1)=j+1` y del orden 2 módulo 3.

Elegir `a,b` uniformes e independientes en el campo. La salida de longitud `n` tiene coordenada `i` igual al coeficiente constante de `a·b^i`, para `0 ≤ i < n`. Para cualquier paridad no vacía de coordenadas, el polinomio correspondiente en `b` es no nulo de grado a lo sumo `n−1`. Fuera de sus raíces, variar `a` hace uniforme el coeficiente constante. El sesgo es a lo sumo `(n−1)/2^m`.

Poner `d=d(n)` y elegir el menor `m=2·3^j` con `m ≥ ⌈log₂(n−1)⌉ + 6·2^(d−1)`. Cada copia tiene sesgo `α ≤ 2^(−6·2^(d−1))`. Emitir el XOR de `d` copias independientes. Por el teorema 2 de Viola, la diferencia de expectativas de signos de cualquier polinomio de grado `d` es a lo sumo `16 α^(1/2^(d−1)) ≤ 1/4`. La diferencia de probabilidades de aceptación es a lo sumo `1/8`.

La semilla usa `2dm = O(d log n + d·2^d) = O(n/log n) = o(n)` bits. El campo se construye directamente y las multiplicaciones binarias cuestan tiempo polinómico en `m`. El algoritmo ignora el circuito recibido. Si la aceptación uniforme es al menos `2/3`, la aceptación generada es positiva. Una salida satisfactoria tiene masa al menos `2^(−2dm)`, superior a `n^k/2^n` eventualmente.

## Verificación y límites

`python -B research/parity_log_sampler_check.py` comprueba irreducibilidad en tres grados y enumera todos los sesgos lineales en un campo pequeño. La cota general para grado creciente procede de Viola. El código es una implementación de referencia con aritmética entera y no está optimizado para tamaños grandes.

La construcción exige grado aproximadamente menor que `log₂ n`. Para aridad polilogarítmica general, la semilla de esta prueba puede superar `n`. La ruta no cubre `SYM⁺` arbitrario ni `ACC⁰` general y no resuelve P vs NP.

Fuentes primarias — [Viola, *The sum of d small-bias generators fools polynomials of degree d*, teorema 2](https://www.khoury.northeastern.edu/home/viola/papers/d.pdf), [Santhanam, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35).
