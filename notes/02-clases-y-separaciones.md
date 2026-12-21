# 02 — Clases, inclusiones y separaciones conocidas

> Estado: **borrador fundacional**. Enunciados estándar; las pruebas
> (jerarquía del tiempo, Savitch, etc.) se completarán en la Fase 1.

## 1. Mapa de inclusiones demostradas

`[TEOREMA]` Las inclusiones siguientes son ciertas:

```
P ⊆ NP ⊆ PSPACE ⊆ EXP
P ⊆ coNP ⊆ PSPACE
NP ⊆ PH ⊆ PSPACE        (PH = jerarquía polinómica)
P ⊆ PH
```

donde `EXP = ⋃_k DTIME(2^{n^k})` y `PSPACE = ⋃_k DSPACE(n^k)`.

- `P ⊆ NP`: §6 de `notes/01`.
- `NP ⊆ PSPACE`: un verificador no determinista de tiempo polinómico
  puede simularse guardando solo la configuración actual (polinómico en
  espacio), aunque el número de ramas sea exponencial. `[TEOREMA]`
- `PSPACE ⊆ EXP`: hay solo `2^{poly(n)}` configuraciones de espacio
  polinómico; sin repeticiones, el tiempo es exponencial. `[TEOREMA]`

## 2. Separaciones demostradas (incondicionales)

- `P ≠ EXP` `[TEOREMA]`: jerarquía del tiempo (diagonalización).
  Hay problemas decidibles en tiempo exponencial y no en ningún tiempo
  polinómico. **Esto no resuelve P vs NP**: el hueco entre P y EXP es
  enorme; NP podría estar en cualquiera de los dos lados.
- `P ≠ PSPACE` `[TEOREMA]` (jerarquía del espacio: `DSPACE(poly)` es
  estrictamente menor que, p. ej., `DSPACE(n^3)` ya en la jerarquía,
  y `P ⊆ DSPACE(poly)`). Lo abierto es `NP = PSPACE` y `P = NP`.
- Jerarquía del espacio: `DSPACE(s(n)) ⊊ DSPACE(s'(n))` si
  `s'(n)/s(n)` crece sin cota. `[TEOREMA]` (Savitch: `NSPACE(s) ⊆
  DSPACE(s^2)`; por tanto `P = DSPACE(poly)`... no: `PSPACE` es el
  cierre. Savitch implica `PSPACE = NSPACE(poly)`.)
- `LOGSPACE ⊊ P` `[TEOREMA]` (jerarquía del tiempo aplicada a
  espacio logarítmico, vía simulación de tiempo).

## 3. Separaciones abiertas (el corazón del asunto)

| Pregunta | Estado | Comentario |
|---|---|---|
| `P = NP?` | `[ABIERTO]` | El problema. |
| `NP = coNP?` | `[ABIERTO]` | Se conjetura falso. Si es verdadero, PH colapsa a `Σ_2`. |
| `NP = PSPACE?` | `[ABIERTO]` | Se conjetura falso (PSPACE-completitud es "más difícil"). |
| `P = PSPACE?` | `[TEOREMA]` (falso) | Por jerarquía del espacio. |
| `BPP ⊆ P?` | `[ABIERTO]` | Si `P ≠ NP`, la respuesta sería probablemente sí vía resultados de derandomización... (dejar abierto, Fase 3). |

## 4. Cotas inferiores incondicionales: lo poco que se sabe

Honestidad: las cotas inferiores en tiempo para problemas concretos
son débiles fuera de clases restringidas.

- **Conteo / existencia** `[TEOREMA]`: existen funciones booleanas
  que requieren circuitos de tamaño `2^{Ω(n)}` (por conteo: hay
  `2^{2^n}` funciones y solo `2^{O(s log s)}` circuitos de tamaño `s`).
  Esto prueba *existencia*, no dificultad de una función explícita.
- **Clases restringidas** `[TEOREMA]`: cotas exponenciales para
  circuitos de profundidad constante (AC^0), monótonos, de puertas
  especiales, etc. (Sipser–Lautemann, Håstad, etc.).
- **Circuitos generales, función explícita** `[ABIERTO]`: la mejor
  cota superpolinómica conocida para funciones explícitas es muy débil
  frente a lo que se sospecha (se conjetura cota exponencial para, p. ej.,
  la paridad o el orden de un grafo). Este es el cuello de botella
  clásico: ver `notes/04` y `notes/05`.
- **Tiempo de algoritmo (no circuito)** `[TEOREMA]`: para clases
  especiales (p. ej., problemas de espacio logarítmico) hay cotas
  polinómicas inferiores; para SAT no hay ninguna cota superpolinómica
  incondicional conocida. Ese vacío *es* P vs NP.

## 5. Problemas PSPACE-completos como contraste

Ejemplos: QBF (fórmulas cuantificadas), juego de Go de tamaño
parámetro, etc. `[TEOREMA]` Si `NP = PSPACE` entonces... todo
PSPACE-completo estaría en NP. Se sospecha que no. Sirven como
testigo de que "NP" no es el techo de la dificultad "verificable":
QBF tiene cuantificadores universales que NP no captura.

## 6. Qué NO se puede concluir de lo anterior

1. `P ≠ EXP` **no** implica `P ≠ NP`.
2. Cotas para AC^0 o para circuitos monótonos **no** implican cotas
   para circuitos generales ni para algoritmos.
3. La existencia de funciones con circuitos exponenciales **no**
   implica que SAT sea difícil: SAT es una función concreta y explícita.
   La distancia entre "existe una función difícil" y "esta función
   concreta es difícil" es exactamente el obstáculo de las barreras.

## Referencias

- Sipser, *Introduction to the Theory of Computation*, Cap. 8–9.
- Arora & Barak, Cap. 3 (jerarquías), Cap. 8 (circuitos).
- Papadimitriou, Cap. 11–12 (espacio, jerarquías).
