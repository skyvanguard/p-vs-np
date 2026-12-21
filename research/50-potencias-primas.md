# Investigación 50 — Conteos módulo una potencia prima

## Resultado

Para un primo fijo `p`, exponente fijo `r ≥ 1` y aridad fija `w`, considerar una puerta booleana arbitraria del conteo de conjunciones módulo `p^r`. Cada conjunción tiene a lo sumo `w` literales. Existe un muestreador explícito con semilla `O_{p,r,w}(log n)` que cambia la probabilidad de aceptación en a lo sumo `1/8`.

El resultado incluye módulos impares. Para la clase correspondiente de circuitos de tamaño polinómico, la aplicación del teorema 21 de Santhanam da una cota inferior contra circuitos LOGTIME-uniformes. La construcción depende de un generador externo y no resuelve `ACC⁰` general ni P vs NP.

## Reducción a polinomios

Sean `z_i ∈ {0,1}` los valores de las conjunciones y `t = Σ z_i` su suma entera. Por la identidad de Lucas, el dígito `j` de `t` en base `p` es `binom(t,p^j) mod p`. También es el polinomio simétrico elemental `e_{p^j}(z)` sobre `F_p`. Cada `z_i` se representa por un producto de hasta `w` factores `x_l` o `1−x_l`.

Así, los primeros `r` dígitos son polinomios de grado a lo sumo `D = w·p^(r−1)` en los bits de entrada. Toda combinación lineal de estos polinomios tiene grado a lo sumo `D`.

El teorema 5 de Mukhopadhyay, Shpilka y Lovett proporciona un generador de bits que engaña a la distribución de cualquier polinomio de grado fijo `D` sobre `F_p`, con error estadístico `ε` y semilla `O_{p,D,ε}(log n)` para `p` impar. Para `p=2` se puede usar la construcción de [49](49-simetria-periodica.md).

Para cada `λ ∈ F_p^r`, el carácter de la combinación lineal de dígitos cambia de expectativa en a lo sumo `2ε`. Por inversión de Fourier, cada probabilidad puntual del vector de dígitos cambia a lo sumo `2ε`. La distancia estadística conjunta es entonces a lo sumo `p^r ε`. Elegir `ε = 1/(8p^r)` da la cota para cualquier función booleana de los dígitos.

Si la aceptación uniforme es al menos `2/3`, alguna salida generada es satisfactoria. Su masa es al menos `2^(−s)` para semilla de longitud `s = O(log n)`, suficiente para el requisito `n^k/2^n` de Santhanam para cada `k` fijo y `n` grande. El generador se evalúa sin leer la descripción del circuito.

## Comprobación y límites

`python -B research/prime_power_digits_check.py` comprueba la identidad de los dígitos en ejemplos finitos. `prime_power_digits.py` evalúa los polinomios elementales mediante coeficientes de `∏(1+z_i X)`. No implementa el generador externo.

La aridad y el período son constantes en esta aplicación. El teorema externo no aporta aquí una cota útil para `w` polilogarítmico creciente. Tampoco se deduce una garantía conjunta para períodos con varios factores primos distintos.

Fuentes primarias — [Mukhopadhyay, Shpilka y Lovett, *Pseudorandom generators for CC⁰[p] and the Fourier spectrum of low-degree polynomials over finite fields*, definición 2 y teorema 5](https://ieee-focs.org/FOCS-2010-Papers/Pseudorandom-generators-for-CC0%5Bp%5D-and-the-Fourier-spectrum-of-low-degree-polynomials-over-finite-f.pdf), y [Santhanam, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35).
