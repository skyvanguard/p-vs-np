# Investigación 19 — Productos de secuencias y complejidad lineal

## Construcción

La familia de [18](18-sesgo-y-recurrencias.md) falla por su recurrencia corta. Se puede ampliar usando productos por coordenadas. Sea `N=2ⁿ`, elegir un primo m entre 4n y 8n y trabajar en `F=GF(2ᵐ)`. Fijar una forma lineal no nula ℓ. Para cada j elegir independientemente `aⱼ,bⱼ` uniformes en `F\{0}`. Definir

`Xⱼ(t)=ℓ(aⱼ bⱼᵗ)` y `Y(t)=X₀(t) XOR (AND_{j=1}^d Xⱼ(t))`, para `0≤t<N`.

Para n suficientemente grande tomar `d=⌊log_m(N/4)⌋`. Cada tabla tiene un circuito de tamaño polinómico en n. Se evalúan las potencias por exponenciación binaria, y se combinan los bits con d puertas. El tamaño es `O((d+1)n m²)` con multiplicación de campo de costo cuadrático.

## Sesgo

Para cualquier conjunto no vacío I de posiciones, el sesgo de la paridad de Y es a lo sumo `(N−1)/(2ᵐ−1) + 1/(2ᵐ−1)`. Condicionar en todos los factores del producto deja el sumando X₀ independiente. Con `Q(z)=Σ_{t∈I}zᵗ`, si `Q(b₀)≠0`, la forma lineal de un elemento uniforme no nulo tiene sesgo de valor absoluto `1/(2ᵐ−1)`. La probabilidad de raíz es a lo sumo `(N−1)/(2ᵐ−1)`. Esta cota uniforme es pequeña para todo I.

## Complejidad de recurrencia

Como `m` es primo, para `0<|u−v|<m` el exponente `2ᵘ−2ᵛ` es coprimo con `2ᵐ−1`. Por tanto, para dos tuplas distintas de índices `u₁,…,u_d` y `v₁,…,v_d` en `[0,m)ᵈ`, la probabilidad de que coincidan los productos `∏ bⱼ^(2^uⱼ)` y `∏ bⱼ^(2^vⱼ)` es `1/(2ᵐ−1)`. Basta condicionar en todos los b salvo uno donde difieran las tuplas. La probabilidad de que alguno de estos productos coincida con una potencia conjugada de b₀ es, por unión, a lo sumo `m·mᵈ/(2ᵐ−1)`. Los conjugados de b₀ son distintos salvo cuando b₀=1.

Con probabilidad al menos `1−[(mᵈ)²+m·mᵈ+1]/(2ᵐ−1)`, las `R=mᵈ+m` raíces anteriores son todas distintas. Al expandir la forma lineal mediante la traza, cada secuencia X es una suma de m exponenciales con coeficientes no nulos. El producto expande a `mᵈ` exponenciales, también con coeficientes no nulos. La suma con X₀ conserva las R raíces bajo el evento de distinción.

La matriz de Hankel `H[i,j]=Y(i+j)` para `0≤i,j<R` factoriza como una Vandermonde, una diagonal invertible y la traspuesta de la Vandermonde, sobre F. Es invertible. Así, los primeros `2R−1` bits no satisfacen ninguna recurrencia de orden menor que R. Caben en la tabla porque `mᵈ≤N/4` y `m=O(n)`. Además `mᵈ>N/(4m)`, de modo que la cota inferior de orden crece como `Ω(N/n)`.

## Alcance

Esta familia evita con alta probabilidad el distinguidor de recurrencia corta de [18](18-sesgo-y-recurrencias.md). No se ha demostrado que engañe a una máquina de una cinta. Podría existir otro test eficiente que use su estructura algebraica. Tampoco se ha demostrado que sea una distribución adecuada para una cota inferior de MCSP. El objetivo siguiente es estudiar sus restricciones y otros posibles distinguidores.

**Falla adicional.** En los primeros `3m` bits, el producto es cero con probabilidad al menos `1−3m·(2^(m−1)/(2^m−1))^d`, que tiende a uno. Basta aplicar el detector de [18](18-sesgo-y-recurrencias.md) a ese prefijo para aceptar casi todas las muestras y una fracción a lo sumo `2^(−m)` de las tablas uniformes. La alta complejidad lineal global no protege contra este ataque. [20](20-combinar-secuencias.md) estudia una combinación menos dispersa.

## Comprobación finita

```bash
python -B research/mcsp_product_check.py
```

El script construye un campo pequeño y verifica la independencia de las raíces y el rango de Hankel mediante eliminación sobre F₂. Las garantías asintóticas proceden de la prueba anterior.
