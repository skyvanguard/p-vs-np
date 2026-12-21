# Investigación 36 — Tamaño cuantitativo para separadores AC⁰

## Cota

Para cada profundidad fija `D` existe una constante `c_D>0` tal que, para `ℓ` suficientemente grande, la promesa de [25](25-mcsp-aproximado-uniforme.md) no tiene separadores AND/OR/NOT de profundidad `D` y tamaño a lo sumo `2^{2^{c_D√ℓ}}`. Aquí `N=2^ℓ` y `s=v=2^⌈√ℓ⌉`. La cota incluye tamaños mayores que cualquier cuasipolinomio en `N`. Es una ampliación del resultado polinómico de [28](28-cotas-ac0-mcsp.md).

## Parámetros

Braverman demuestra que la independencia de orden `r ≤ A_D (log(15m/ε))^{B_D}` basta para engañar con error `ε` a circuitos de profundidad `D` y tamaño `m`, con constantes positivas dependientes de `D`. Fijar `ε=1/3`. La distribución de [28](28-cotas-ac0-mcsp.md) usa evaluaciones polinómicas y es `k`-independiente para `k=⌊s/(32ℓ²)⌋`. Cada tabla de su soporte tiene un circuito de tamaño a lo sumo `s`.

Elegir `c_D=1/(2B_D)` aumentando antes `B_D` si hace falta. Para `m≤2^{2^{c_D√ℓ}}`, tenemos `log₂ r ≤ B_D c_D√ℓ+O_D(1) = √ℓ/2+O_D(1)` al tomar la cota suficiente de Braverman. En cambio `log₂ k=√ℓ−O(log ℓ)`. Por tanto, la distribución engaña al supuesto separador para `ℓ` grande. Podemos aplicar el teorema con una cota de tamaño al menos `N` y no mayor que el límite indicado, lo que también cubre circuitos con menos puertas que entradas.

El separador acepta siempre la distribución positiva. Una tabla uniforme cae fuera de la clase negativa con probabilidad a lo sumo `2^(q−N)(N+1)^d=o(1)`, por el conteo de [25](25-mcsp-aproximado-uniforme.md), donde `d=⌈N/v⌉`. Así, la diferencia de aceptación tiende a uno y contradice el error `1/3`.

## Alcance

La constante depende de la profundidad. El argumento usa el teorema de Braverman y no da una cota para circuitos generales ni para profundidad creciente arbitraria. Los tamaños enormes se expresan simbólicamente. La formalización de la nota 28 y de este uso cuantitativo permanece pendiente.

Fuente principal — Mark Braverman, [Poly-logarithmic independence fools AC⁰ circuits](https://www.cs.toronto.edu/~mbraverm/Papers/FoolAC0v7.pdf), corolario 2. Véase también la [formalización de GapMCSP en Cslib](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/MCSP/AC0LowerBound.html) para el argumento mediante independencia limitada.
