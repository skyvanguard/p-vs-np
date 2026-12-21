# 06 — Historial y cronología verificable

> Solo hechos con fuente primaria o texto canónico. Las fechas de
> anuncio vs. publicación se distinguen cuando importan.

| Año | Hecho | Fuente |
|---|---|---|
| 1955 | Stephen Cook formula el problema de la complejidad de la demostración de teoremas (tesis). | Cook (tesis, 1955) |
| 1965–66 | Leonid Levin presenta el problema de búsqueda universal ("Levin search"). | Levin (1965–66; publ. 1973) |
| 1971 | **Cook** publica el teorema de NP-completitud de SAT. | Cook, STOC 1971 |
| 1972 | **Karp** reduce 21 problemas combinatorios a SAT / entre sí. | Karp, 1972 |
| 1975 | **Baker–Gill–Solovay:** la relativización bloquea pruebas genéricas. | SIAM J. Comput. 1975 |
| 1993/94 | **Razborov–Rudich:** barrera de natural proofs. | Ann. 1993; CC 1995 |
| 2000 | El Clay Mathematics Institute incluye P vs NP entre los 7 Millennium Prize Problems. | Clay Math. Inst. |
| 2004 | **AKS:** primalidad en P (ejemplo célebre de problema "difícil" que resulta ser fácil). | Agrawal–Kayal–Saxena |
| 2009 | **Aaronson–Wigderson:** barrera de algebrización. | STOC 2009 |
| 1-ago-2026 | OpenAI publica los *Ten Advances* (10 resultados, con Lean). Auditoría humana posterior: sin error sustantivo confirmado en los principales examinados, con reservas. | OpenAI; arXiv:2608.14673 |
| 5-oct-2026 | **3SUM/APSP:** Alman & Vassilevska Williams (con modelo interno de Anthropic) rompen la conjetura de 3SUM. | arXiv:2610.06783 |
| 25–27-oct-2026 | **ETH falsa (claim):** OpenAI (25-oct) y Claude/Anthropic (27-oct) publican algoritmos para 3-SAT en `2^{o(n)}`. Examen comunitario en curso (Impagliazzo–Paturi–Williams); no certificado. | Repos `openai/math`, `anthropics/formal-math/eth/` |
| 23–24-nov-2026 | **VP ≠ VNP (claim):** Anthropic/Claude y OpenAI separan la versión algebraica de P vs NP, con Lean. **No** implica P vs NP (Fortnow). | Repos `anthropics/formal-math/vp-vnp/`, `openai/math` |
| dic-2026 | P vs NP sigue abierto (Clay; Fortnow; Quanta). Los rumores de "P = NP" / criptografía rota no están verificados. | Clay; Quanta 3-dic-2026 |

## Lectura de la cronología

1. El problema se *enunció* y se *estructuró* en menos de una década
   (1955–1975): definiciones, NP-completitud y primera barrera.
2. Desde entonces, el progreso ha sido en **subresultados** (clases
   restringidas, sistemas de prueba débiles, cotas para familias)
   y en **barreras** (1993, 2009), no en la separación misma.
3. Las "resoluciones" periódicas publicadas en preprints no han
   resistido revisión: la mayoría fracasa por errores locales o por
   ignorar una barrera. Se registran aquí solo como fenómeno
   sociológico, no como literatura científica vigente.
4. El problema sigue abierto a la fecha de esta investigación; ninguna
   fuente verificable (Clay, literatura revisada) anuncia una
   resolución aceptada.

## Referencias

- Cook (1971); Karp (1972); Baker–Gill–Solovay (1975);
  Razborov–Rudich (1993/95); Aaronson–Wigderson (2009).
- Clay Mathematics Institute, *P vs NP*.
- Fortnow, *The Status of the P versus NP Problem* (ACM Notices, 2009) —
  panorama de época, útil como punto de partida histórico.
