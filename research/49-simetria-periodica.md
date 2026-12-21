# Investigación 49 — Simetría periódica sobre conjunciones

## Resultado

Para un entero fijo `r ≥ 1`, considerar una puerta que aplica una función booleana arbitraria al número de conjunciones verdaderas módulo `2^r`. Si cada conjunción tiene aridad a lo sumo `w = ⌊D/2^(r−1)⌋`, donde `D = d(n)` de [48](48-paridad-y-aridad-logaritmica.md), existe un muestreador explícito de tiempo polinómico que cambia la probabilidad de aceptación en a lo sumo `1/8`.

Como en la nota 48, una función que acepta al menos dos tercios de las entradas tiene una asignación satisfactoria fija con masa al menos `n^k/2^n` para cada `k` fijo y `n` suficientemente grande. La construcción se puede usar en el teorema 21 de Santhanam para la clase LOGTIME-uniforme de tamaño polinómico correspondiente. Incluye, por ejemplo, `MOD 4` y `MOD 8` de conjunciones de aridad logarítmica con el factor indicado.

## Por qué funciona

Sean `z₁,…,z_M` los valores de las conjunciones y `t` su suma entera. El bit `j` de `t` es `binom(t, 2^j) mod 2`, por la identidad de Lucas. También se ve al expandir `(1+X)^t` sobre `F₂` según los bits de `t`. Esa cantidad es el polinomio simétrico elemental de grado `2^j` en los `zᵢ`.

Cada `zᵢ` tiene grado a lo sumo `w` sobre `F₂`. Por tanto, el XOR de cualquier selección de los primeros `r` bits de `t` es un polinomio en las entradas de grado a lo sumo `w·2^(r−1) ≤ D`. La expansión de Fourier de la función de signo de la puerta sobre esos `r` bits tiene suma de valores absolutos de coeficientes a lo sumo `2^r`.

Usar `D` copias independientes del generador de sesgo pequeño de la nota 48, con `m` el menor `2·3^j` que satisface `m ≥ ⌈log₂(n−1)⌉ + (6+r)·2^(D−1)`. La cota de Viola da error de signo a lo sumo `16·2^(−6−r)` por carácter. Al sumar, el error de signo es a lo sumo `1/4`, y el de probabilidad a lo sumo `1/8`.

La semilla usa `2Dm` bits, que son `O_r(n/log n) = o(n)` para `r` fijo. El muestreador ignora el circuito y calcula únicamente la asignación. Una salida satisfactoria tiene masa al menos `2^(−2Dm)`.

## Comprobación y límites

Ejecutar `python -B research/periodic_symmetric_sampler_check.py` y `python -B research/parity_log_sampler_check.py`. Los primeros casos enumeran caracteres y comprueban sus grados en ejemplos pequeños. La garantía general depende del teorema 2 de Viola, citado en [48](48-paridad-y-aridad-logaritmica.md).

La puerta debe depender del conteo solo mediante sus `r` bits inferiores. Una puerta simétrica arbitraria puede distinguir conteos que coinciden módulo `2^r`. La prueba no cubre esa clase ni `ACC⁰` general. La derivación no está formalizada en Lean.
