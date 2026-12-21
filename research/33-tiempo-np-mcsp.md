# Investigación 33 — Una hipótesis temporal sobre NP

## Régimen original

Escribir `Q_a = DTIME(2^{O((log(n+2))^a)})`. Para la promesa de [25](25-mcsp-aproximado-uniforme.md), si `NP ⊆ Q_a` para algún `1≤a<√2`, existen separadores P-uniformes de tamaño `N^{1+o(1)}`. La cota inferior buscada implicaría que NP no está contenido en esa clase temporal.

La nota [32](32-conteo-local-mcsp.md) usa conteos aproximados en `FP^Σ₂P`. Basta obtener una cota temporal para `Σ₂P`. Elegir un racional `b>a` con `b<√2`. Para una relación `L∈Σ₂P`, escribir su condición como `∃y R(x,y)` con `R∈coNP` y testigos de longitud polinómica. El complemento de NP también está en `Q_b` por cierre del tiempo determinista bajo complemento.

Para entradas de longitud `n`, fijar una cota construible `T(n)=2^{O((log(n+2))^b)}` que cubra el algoritmo de `R` sobre todos esos pares. El lenguaje de instancias positivas de `L` con relleno unario de longitud `T(n)` pertenece a NP. Una máquina adivina `y` y ejecuta el algoritmo de `R` en tiempo polinómico en la entrada rellenada. Aplicando la hipótesis sobre NP a este lenguaje se obtiene tiempo `2^{O((log T(n))^b)} = 2^{O((log(n+2))^{b²})}`. Construir el relleno cabe en la misma cota. Se puede elegir `T` con longitud calculable en tiempo polinómico en `T`.

En las consultas locales de la nota 32, `log L=O(√ℓ)` para una longitud de consulta `L`. Sustituir el algoritmo de `Σ₂P` da tiempo `2^{O(ℓ^{b²/2})}=N^{o(1)}`. Una simulación por circuitos con sobrecosto polinómico y las `N^{1+o(1)}` consultas conservan el tamaño indicado.

## Otro calendario de parámetros

El mismo argumento admite `s=v=2^{⌈log₂(ℓ+2)⌉²}`. En este caso las consultas tienen `log L=O(log²(ℓ+2))`. Si `NP ⊆ QP`, donde `QP=⋃_{a≥1} Q_a`, existe un exponente fijo para SAT y las reducciones polinómicas dan un exponente fijo para NP. El argumento anterior coloca `Σ₂P` en algún `Q_c`. Por tanto el tiempo local es `2^{O(log^{2c}(ℓ+2))}=N^{o(1)}`.

Para este calendario, demostrar una cota inferior P-uniforme `N^{1+δ}` implicaría `NP ⊄ QP`. Es una consecuencia más fuerte que `P≠NP` y requiere demostrar la cota para el calendario especificado. No se ha demostrado tal cota.

## Alcance formal

`LocalCounting.lean` comprueba el doble conteo finito y el agotamiento por reducción de candidatos de la nota 32. El argumento de relleno y las cotas temporales de esta nota permanecen escritos. No se afirma una separación incondicional.
