# Investigación 51 — Conteos con módulos compuestos

## Extensión propuesta

Para un módulo fijo `m ≥ 2` y aridad fija `w`, una suma ponderada de conjunciones de hasta `w` literales es un polinomio de grado a lo sumo `w` sobre `Z/mZ` en el cubo booleano. Una puerta superior que aplica cualquier función al residuo de esa suma queda cubierta por un generador que engañe al polinomio en distancia estadística.

El resumen de Lee, Lovett, Nareddy y Viola (TR26-251) anuncia generadores explícitos para polinomios modulares sobre bits con semilla `2^{O(w m²)} log(n/ε)`. Para parámetros fijos esto es `O(log n)`. La página del informe estaba disponible al consultar la fuente. El servidor de descarga del texto completo estaba temporalmente inactivo, por lo que queda pendiente contrastar el enunciado técnico y la evaluación del generador con el texto íntegro.

## Reducción y error

Representar cada literal por `x_i` o `1−x_i`. Multiplicar los factores de cada conjunción y sumar con sus pesos módulo `m`. La identidad `x_i²=x_i` sobre entradas booleanas permite reducir exponentes sin aumentar el grado. La puerta superior puede ser cualquier función `g: Z/mZ → {0,1}`.

Si el generador garantiza distancia estadística `ε` entre los residuos de `P`, la misma cota vale para `g(P)`. Si su garantía se expresa mediante el carácter aditivo, basta exigir error `ε` para todo polinomio de grado `w`. Aplicar la garantía a `aP` para cada `a ∈ Z/mZ` y usar inversión de Fourier da una distancia estadística de a lo sumo `(m−1)ε/2` entre los residuos.

Con error final a lo sumo `1/8`, toda puerta que acepte dos tercios del cubo tiene alguna salida generada satisfactoria. Su masa es al menos `2^(−s)` para semilla `s=O_{m,w}(log n)`, suficiente para el umbral `n^k/2^n` de Santhanam con `k` fijo. La deducción requiere que el generador sea evaluable en tiempo polinómico uniforme para los parámetros fijos. Bajo esa hipótesis, el teorema 21 se aplica a la clase LOGTIME-uniforme correspondiente.

## Comprobación y límites

`python -B research/modular_conjunctions_check.py` verifica la expansión de conjunciones ponderadas sobre módulos primos y compuestos. `modular_conjunctions.py` implementa la reducción algebraica, sin implementar el generador del artículo.

Esta vía cubre módulos compuestos con varios factores primos y aridad fija. El costo exponencial en `w m²` limita la aridad creciente. No se obtiene una puerta simétrica arbitraria del conteo entero ni una separación de P y NP. La lectura completa del informe y una formalización de la transferencia siguen pendientes.

Fuentes — [Lee, Lovett, Nareddy y Viola, *Pseudorandom Bits for Low-Degree Modular Polynomials*, ECCC TR26-251](https://eccc.weizmann.ac.il/report/2026/251/) y [Santhanam, definición 18 y teorema 21](https://doi.org/10.4230/LIPIcs.CCC.2023.35).
