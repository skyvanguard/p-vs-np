# Investigación 27 — Cotas para DNF y CNF en MCSP aproximado

## Alcance

Para la promesa de [25](25-mcsp-aproximado-uniforme.md), toda DNF separadora requiere al menos `2^M` términos y toda CNF separadora al menos `2^w` cláusulas, donde, para `ℓ` suficientemente grande,

- `N=2^ℓ`, `s=v=2^⌈√ℓ⌉`, `d=⌈N/v⌉`;
- `h=⌊√ℓ/2⌋`, `M=⌊s/(h+3)⌋`, `w=⌊s/(2ℓ)⌋`.

Ambas cotas son superpolinómicas en `N`. Se cuentan términos y cláusulas sobre los bits de la tabla de verdad. Estas cotas para profundidad dos no se extienden a circuitos generales y no separan P de NP.

## DNF

Sean `q` y `k=⌈2d+2√(dQ)+2Q⌉`, con `Q=q ln 2+1`, los parámetros de [26](26-entradas-esenciales-mcsp.md). Para cualquier elección de `k` posiciones libres y cualquier asignación fuera de ellas existe una extensión negativa. Para cada tabla positiva, a lo sumo `Σ_{j<d} binom(k,j)` extensiones quedan a distancia menor que `d`. La unión sobre las `2^q` tablas positivas ocupa menos de `2^k`, por la desigualdad de [26]. Si quedan más posiciones libres, fijar las adicionales da el mismo resultado. Por tanto, cada término satisfacible de una DNF separadora tiene menos de `k` variables libres.

Construimos `2^M` tablas positivas. Para `ℓ` grande hay al menos `M` monomios distintos, libres de cuadrados, de grado `h` en `ℓ` variables. En efecto, `binom(ℓ,h) ≥ (ℓ/h)^h` y `h log₂(ℓ/h)` crece más rápido que `⌈√ℓ⌉`. Elegimos `M` monomios y tomamos todas las sumas de subconjuntos sobre `F₂`. Una suma de `m≥1` monomios se calcula con a lo sumo `m(h−1)+4(m−1)≤s` puertas AND, OR y NOT. La función cero usa dos puertas.

Un polinomio multilineal no nulo de grado a lo sumo `h` tiene peso al menos `2^(ℓ−h)`. Basta elegir un monomio maximal por inclusión de variables en su soporte. Al fijar las variables externas, el coeficiente de ese monomio permanece uno. La restricción es no nula como función por la unicidad de la representación multilineal. Cada asignación externa aporta al menos un uno. Aplicado a la diferencia de dos sumas distintas, esto da distancia al menos `N/2^h`. Como `q=o(d)` y `k=(2+o(1))N/v`, dicha distancia supera `k` para `ℓ` grande. Un término con menos de `k` posiciones libres contiene a lo sumo una tabla de la familia. La DNF necesita al menos `2^M` términos.

## CNF

Cualquier patrón sobre a lo sumo `w` posiciones admite una extensión positiva. Construir un circuito que reconozca exactamente las posiciones prescritas con valor uno requiere a lo sumo `2mℓ−1` puertas para `m≥1` posiciones, usando minterms y una disyunción. Si no hay unos, usar la función cero. Así, una cláusula no tautológica de anchura a lo sumo `w` rechazaría alguna tabla positiva. Todas las cláusulas no tautológicas de una CNF separadora tienen anchura al menos `w+1`.

Hay al menos `2^(N−1)` tablas negativas para `ℓ` grande. Las tablas a distancia menor que `d` de alguna positiva son a lo sumo `2^q (N+1)^d = 2^o(N)`, puesto que `q=o(N)` y `d log₂(N+1)=o(N)`. Cada cláusula de anchura al menos `w+1` rechaza a lo sumo `2^(N−w−1)` tablas. Para cubrir todas las negativas se requieren al menos `2^w` cláusulas.

## Verificación y límites

Ejecutar `python -B research/mcsp_depth_two_check.py` desde la raíz. El script comprueba en un caso pequeño la distancia del código de polinomios y la extensión mediante minterms. Las estimaciones asintóticas se justifican arriba. La cota buscada para circuitos generales P-uniformes sigue abierta en este proyecto.
