# Bibliografía (jerarquizada)

Regla: **primario > libro de texto > panorama > divulgación**.
Un resultado se cita por su fuente primaria; los libros sirven para
explicar y verificar, no para inventar enunciados.

## Nivel 1 — Fuentes primarias

- Cook, S. A. *The Complexity of Theorem-Proving Procedures*. STOC 1971.
  → Teorema de Cook–Levin / NP-completitud de SAT.
- Levin, L. A. *Universal Search Problems*. Problemy Peredachi
  Informatsii 9(3), 1973 (presentado 1965–66).
  → NP-completitud, vía búsqueda universal.
- Karp, R. M. *Reducibility Among Combinatorial Problems*. En
  Complexity of Computer Computations (1972).
  → 21 problemas NP-completos.
- Baker, T. P., Gill, R. L., Solovay, R. *Relativizations of the
  P = ? NP Question*. SIAM J. Comput. 4(4), 1975.
  → Barrera de relativización.
- Razborov, A. A., Rudich, S. *Natural Proofs and Their Consequences*.
  Computational Complexity 5, 1995 (anunciado 1993).
  → Barrera de natural proofs.
- Aaronson, S., Wigderson, A. *Algebrization: A New Barrier in
  Complexity Theory*. STOC 2009.
  → Barrera de algebrización.
- Agrawal, M., Kayal, N., Saxena, N. *PRIMES is in P*. Annals of Math.
  160(2), 2004. → Primalidad en P (ejemplo §6 de notes/01).

## Nivel 2 — Libros de texto canónicos

- Arora, S., Barak, B. *Computational Complexity: A Modern Approach*.
  Cambridge UP, 2009. → Referencia principal de este proyecto.
- Papadimitriou, C. H. *Computational Complexity*. Addison-Wesley, 1994.
  → Referencia clásica; Cap. 7–9 (NP), 14–15 (circuitos/pruebas).
- Sipser, M. *Introduction to the Theory of Computation*. Cengage.
  → Jerarquías y fundamentos accesibles.

## Nivel 3 — Panoramas y estado del arte

- Fortnow, L. *The Status of the P versus NP Problem*. ACM Notices
  56(4), 2009. → Foto histórica del estado (no sustituye a primarios).
- Clay Mathematics Institute. *P vs NP* (página oficial del premio).
  → Enunciado público oficial; descripción del ejemplo de Hamiltonian Path.

## Nivel 1b — Otoño 2026: claims de IA con formalización (en examen, no cerrados)

- OpenAI. *The Exponential Time Hypothesis Is False* (manuscrito 25-oct-2026),
  repositorio `openai/math/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/`.
- Anthropic/Claude. *A 2^{o(n)} Time Algorithm for 3-SAT* (27-oct-2026),
  `anthropics/formal-math/eth/` (Lean 4 + comparator/nanoda).
- Anthropic/Claude. *VP ≠ VNP over every field* (23-nov-2026),
  `anthropics/formal-math/vp-vnp/`.
- OpenAI. *VP and VNP are different* (23-nov-2026) y familia 379 (24-nov),
  `openai/math/preprints/VP-and-VNP-are-different-November-23-2026/`.
- Impagliazzo, Paturi & Williams. *ETH Refutation: Examination and Discussion*
  (ethdiscussion.blog, 26-oct-2026) — examen comunitario; **no** es certificación.
- Fortnow. *VP ≠ VNP* (Computational Complexity, 24-nov-2026) — análisis experto;
  concluye que no implica P vs NP.
- Sienicki & Sienicki. *A Human Audit of OpenAI's AI-Generated Mathematical Proofs*,
  arXiv:2608.14673 (v3, 9-sept-2026) — auditoría de los Ten Advances (1-ago-2026).
- Alman & Vassilevska Williams. *Truly Subquadratic 3SUM...* arXiv:2610.06783 (5-oct-2026).

## Nivel 4 — Divulgación seria (contexto, no evidencia)

- Aaronson, S. *The Leaps of Reason*. Riverhead, 2013.
  → Contexto, barreras y filosofía del problema; muy recomendable.
- Aaronson, S. Blog *Shtetl-Optimized* (selección sobre P vs NP).
  → Comentarios puntuales; verificar siempre contra primarios.

## No verificados / no citables como hechos

- Preprints y páginas que anuncian "P = NP" o "P ≠ NP" demostrado.
  Se registran solo en `notes/07` si se evalúan, con el veredicto
  "no verificado" y, cuando se descubra, el motivo del fallo.
  (Existen docenas; ninguno aceptado por la comunidad a la fecha.)
