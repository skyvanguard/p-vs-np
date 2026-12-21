# 04 — Barreras de prueba: lo que una prueba exitosa NO puede ser

> Estado: **borrador fundacional (Fase 2 en curso)**. Enunciados de las
> tres barreras clásicas. La formalización completa (oráculos, PRG,
> oráculos algebraicos) se hará al releer las fuentes en la Fase 2.

## 0. Por qué las barreras importan más que las conjeturas

Antes de intentar una prueba, hay que saber qué *formas* de argumento
ya están refutadas como estrategias generales. Las tres barreras
siguientes no dicen que `P ≠ NP` sea falso ni verdadero: dicen que
ciertas clases enteras de técnicas **no pueden** producir una prueba,
porque esas técnicas serían igualmente válidas en mundos (con oráculo)
donde la respuesta es la contraria. Es el equivalente metodológico de
un control negativo en un experimento.

## 1. Barrera de relativización (Baker–Gill–Solovay, 1975)

`[BARRIERA]` Una **máquina con oráculo** `A` puede consultar una
subrutina "mágica" `A` (un conjunto arbitrario) en un paso. Escribimos
`P^A`, `NP^A` para las clases relativas a `A`.

**Teorema de Baker–Gill–Solovay** `[TEOREMA]`: existen oráculos
`A` y `B` tales que

- `P^A = NP^A` (con el oráculo `A`, sí hay algoritmos rápidos para
  todo lo verificable), y
- `P^B ≠ NP^B` (con el oráculo `B`, no los hay).

Idea de la construcción: se construyen `A` y `B` por diagonalización
(etapas que "matan" a los posibles algoritmos rápidos de cada caso),
explotando que el oráculo puede diseñarse *después* de conocer los
algoritmos candidatos.

**Corolario** `[BARRIERA]`: cualquier prueba de `P = NP` o de
`P ≠ NP` que funcione **idénticamente** con oráculos (es decir, que
solo use propiedades formales de las máquinas, sin explotar la
estructura concreta de los cálculos) es imposible: aplicarla a `A` y
a `B` daría contradicción. Toda prueba exitosa debe ser
**no-relativizante**: debe usar algo especial de la computación sin
oráculo (p. ej., la estructura de los circuitos o de los programas).

## 2. Barrera de natural proofs (Razborov–Rudich, 1993/94)

`[BARRIERA]` Una cota inferior de circuitos para una función explícita
puede presentarse como una **propiedad** de funciones booleanas
`𝒫` (p. ej., "tener circuitos pequeños") con tres rasgos:

1. **Constructiva:** decidible en tiempo polinómico en `2^n`.
2. **Grande:** contiene a casi todas las funciones.
3. **Útil:** si una función explícita `f` está fuera de `𝒫`, entonces
   `f` requiere circuitos grandes.

**Teorema de Razborov–Rudich** `[TEOREMA]`: si existen PRG (generadores
pseudoaleatorios) suficientemente buenos — como los que la criptografía
supone —, entonces **no existe** ninguna propiedad natural útil.

Idea: un PRG genera funciones que *parecen* aleatorias (y por tanto
deberían estar fuera de toda propiedad grande y constructiva), pero que
en realidad tienen descripción corta, luego circuitos pequeños. Una
prueba "natural" clasificaría erróneamente a esas funciones.

**Corolario** `[BARRIERA]`: probar cotas inferiores de circuitos para
funciones explícitas (la vía clásica hacia `P ≠ NP`) exige propiedades
**no naturales**: que no capturen a casi todas las funciones, o que no
sean constructivas, o que dependan finamente de la función concreta.
Casi todas las técnicas "genéricas" de cotas inferiores conocidas
caen en la trampa natural.

## 3. Barrera de algebrización (Aaronson–Wigderson, 2009)

`[BARRIERA]` Las pruebas modernas suelen usar circuitos con puertas
aritméticas (suma, multiplicación) o polinomios. Aaronson y Wigderson
extienden la relativización: un **oráculo algebraico** es un oráculo
que responde consultas "algebraicas" (evaluación de polinomios en un
campo grande), y una prueba **algebriza** si su argumento se traslada
a ese mundo enriquecido.

**Teorema de Aaronson–Wigderson** `[TEOREMA]`: existen oráculos
algebraicos que separan / igualan `P` y `NP` de la misma manera que
los oráculos clásicos de Baker–Gill–Solovay, por lo que las pruebas
que algebrizan tampoco pueden resolver `P vs NP`.

**Corolario** `[BARRIERA]`: ni siquiera explotar la estructura
algebraica de los circuitos basta si el argumento es "demasiado
general" en el sentido de trasladarse a un mundo con oráculo
algebraico. La prueba debe usar la estructura *concreta* (p. ej., la
forma específica de las puertas booleanas, no solo su álgebra).

## 4. Tabla de trabajo: técnica × barrera

| Técnica | Relativiza? | Natural? | Algebriza? | Veredicto inicial |
|---|---|---|---|---|
| Diagonalización genérica | Sí | — | — | Bloqueada por BGS |
| Cotas de circuitos por propiedades genéricas | Sí (a menudo) | Sí | Sí | Bloqueada por RR y AW |
| Análisis de algoritmos concretos (p. ej., de SAT) | No necesariamente | No | No | No bloqueada por estas barreras; otro problema: probar cotas para *todos* los algoritmos |
| Complejidad de pruebas (resolución, álgebra) | No (trabaja con sistemas de prueba concretos) | No | Parcialmente | Ruta activa, ver `notes/05` |
| Métodos estructural/específicos de la función | No | No | No | Ruta activa, ver `notes/05` |

## 5. Lo que las barreras NO dicen

1. No son teoremas de imposibilidad: `P ≠ NP` podría ser demostrable
   por una técnica no relativizante, no natural y no algebrizante.
2. No dicen que una familia sea "inútil": muchos resultados parciales
   (AC^0, monótonos) son naturales y *válidos* para clases restringidas;
   la barrera es sobre resolver el problema completo.
3. La barrera de natural proofs **depende** de la existencia de PRG
   buenos (suposición criptográfica estándar, no teorema). Si los PRG
   buenos no existieran, la barrera caería — pero eso mismo implicaría
   resultados estructurales fuertes (p. ej., `P = BPP`-tipo). La
   dependencia debe anotarse, no ocultarse.

## Referencias

- Baker, Gill & Solovay, *Relativizations of the P = ? NP Question*,
  SIAM J. Comput. 4(4), 1975.
- Razborov & Rudich, *Natural Proofs and Their Consequences*,
  Computational Complexity 5, 1995 (anunciado 1993).
- Aaronson & Wigderson, *Algebrization: A New Barrier in Complexity
  Theory*, STOC 2009.
- Aaronson, *The Leaps of Reason* (cap. sobre barreras; divulgación).
