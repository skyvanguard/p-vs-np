# Investigación 30 — Cotas para módulos de una potencia prima

## Resultado

La promesa de [25](25-mcsp-aproximado-uniforme.md) no admite separadores de tamaño polinómico y profundidad constante en AC⁰[q], para cada potencia prima fija `q=p^a`. Se permiten puertas AND, OR, NOT y MOD_q de fan-in ilimitado. La demostración usa la cota de correlación del [preprint de Chattopadhyay et al.](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/), teorema 1, y aproximación polinómica de Razborov y Smolensky. No cubre combinaciones de módulos de distintos primos.

## Función difícil

Fijar profundidad `D` y exponente `c` para un posible separador de tamaño `N^c`, con `N=2^ℓ`. Los circuitos de profundidad `D+O(1)` y tamaño `N^{max(c,2)+2}` admiten aproximaciones puntuales con error `η=N^-3` mediante polinomios booleanos sobre `F_p` de grado `d=poly(ℓ)`. Esto sigue de la aproximación probabilística de AND y OR. MOD_{p^a} tiene una representación exacta de grado constante sobre `F_p` usando las funciones simétricas elementales de grados `p^j`, que extraen los dígitos de la suma en base `p`. Una salida de campo se convierte en bit mediante la potencia `p-1` cuando corresponde.

Tomar `k=4ℓ` bloques y una longitud impar `b≥64d²` de orden polinómico en `ℓ`. Sea `h` el XOR de las mayorías de los bloques. La cota citada da correlación a lo sumo `(4d/√b)^k≤N^-4` con cualquier polinomio booleano de grado `d`. Por aproximación, la correlación con los circuitos anteriores es a lo sumo `N^-4+2η`. Variables adicionales ignoradas por `h` no cambian la cota, pues se pueden fijar antes de aplicarla.

## Generador local

Sea `L` la menor potencia de dos al menos `kb`. Interpretar los `L` bits de entrada de `h` como posiciones indexadas por `F_L`, ignorando los sobrantes. Sea `t=⌈ℓ/log₂ L⌉-1`. Hay al menos `N` polinomios distintos de grado a lo sumo `t` sobre `F_L`. Para cada índice `i`, usar sus dígitos en base `L` como coeficientes de un polinomio `P_i`. El conjunto `S_i` es el grafo de `P_i` sobre el campo, dentro de un universo de `L²` posiciones. Dos conjuntos distintos se intersectan en a lo sumo `t≤ℓ` posiciones.

Con semilla `z` uniforme de `L²` bits, emitir `G(z)_i=h((z_{(u,P_i(u))})_{u∈F_L})` en un orden fijo. Para cada semilla fijada, evaluar el bit a partir de `i` requiere circuitos de tamaño `poly(ℓ)`: la aritmética de campo, la selección de bits de la semilla y la evaluación de `h` tienen ese costo porque `L=poly(ℓ)`. Por ejemplo, se puede seleccionar cada bit mediante una disyunción de comparaciones con las `L²` posiciones. El circuito resultante queda por debajo de `s=2^⌈√ℓ⌉` para `ℓ` suficientemente grande.

## Seguridad y contradicción

Si un circuito `C` de los tamaños fijados distingue `G` de la tabla uniforme con ventaja mayor que `1/3`, el argumento híbrido de Nisan–Wigderson encuentra un índice `i` para el que sustituir el bit uniforme por `h` cambia la aceptación en más de `1/(3N)` en valor absoluto. Fijar los bits de semilla fuera de `S_i` y las salidas posteriores al índice. Cada salida anterior es entonces una función de a lo sumo `t` bits de entrada, representable por una DNF de tamaño `O(t 2^t)`. Evaluar `C` con el bit `i` igual a cero y a uno permite predecir `h` con ventaja mayor que `1/(3N)`, cambiando el signo si hace falta y fijando el desempate aleatorio. La correlación supera `2/(3N)`.

El predictor añade profundidad constante y tamaño `O(N(t+1)2^t+|C|)`, dentro del límite usado arriba para `ℓ` grande. Contradice la cota `N^-4+2N^-3`. Por tanto, `C` no distingue la distribución generada de la uniforme con esa ventaja. Si `C` separara la promesa, aceptaría todas las salidas de `G` y una tabla uniforme solo con probabilidad `o(1)`, por el conteo de la nota 25. Esto da la contradicción.

La construcción aporta una cota para cada `p^a` fijo. La meta de circuitos generales P-uniformes permanece abierta en el proyecto.

## Comprobación finita

`python -B research/mcsp_design_check.py` comprueba la intersección de grafos de polinomios en un campo pequeño. El argumento asintótico y la cota de correlación externa sostienen el resultado general.
