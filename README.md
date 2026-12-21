# P vs NP — Investigación fundacional

> Estado: **Fase 0.5 — absorbiendo el otoño 2026** (ETH y VP ≠ VNP de OpenAI/Claude; ver `notes/08`). P vs NP es un problema abierto de los
> Millennium Prize Problems (Clay Mathematics Institute). Este repositorio
> **no** contiene una resolución; senta las bases formales, el mapa de
> barreras de prueba y un laboratorio experimental reproducible para
> trabajar con rigor y sin atajos.

## Principio rector

Toda afirmación de este proyecto se clasifica explícitamente:

| Etiqueta | Significado |
|---|---|
| `[TEOREMA]` | Demostrado en la literatura revisada por pares; se cita la fuente primaria. |
| `[CONJETURA]` | Creída plausible por la comunidad, sin demostración. |
| `[ABIERTO]` | Pregunta sin respuesta conocida. |
| `[HEURÍSTICA]` | Observación empírica o intuición; **no** es evidencia de prueba. |
| `[BARRIERA]` | Limitación demostrada sobre *clases enteras de técnicas* de prueba. |

Ningún experimento, preprint no verificado ni argumento informal se
promoverá a `[TEOREMA]` sin demostración completa y revisión cruzada.

## Pregunta central

¿Existe un algoritmo determinista de tiempo polinómico para todo problema
de decisión que admite un certificado verificable en tiempo polinómico?
Equivalentemente: **¿P = NP o P ≠ NP?** `[ABIERTO]`

Si `P ≠ NP`, ningún algoritmo polinómico decide SAT (ni ningún problema
NP-completo). Si `P = NP`, todos los problemas NP-completos caen en P.

## Índice

| Documento | Contenido |
|---|---|
| `PLAN.md` | Plan maestro: fases, entregables, criterios de salida, riesgos y reglas de evidencia. |
| `notes/01-definiciones-formales.md` | Codificación, máquinas de Turing, P, NP (certificados/verificadores), reducciones polinómicas. |
| `notes/02-clases-y-separaciones.md` | Jerarquía conocida, inclusiones probadas, separaciones abiertas y cotas inferiores incondicionales. |
| `notes/03-np-completitud.md` | Cook–Levin, Karp, ejemplos de reducciones, consecuencias lógicas. |
| `notes/04-barreras-de-prueba.md` | Relativización, natural proofs, algebrización: qué técnicas *no* pueden funcionar solas. |
| `notes/05-estrategias.md` | Estrategias vivas, por qué son difíciles, evidencia para `P ≠ NP`, y rutas descartadas. |
| `notes/06-historial.md` | Cronología verificable 1955–2026 y contexto. |
| `notes/08-estado-del-arte-otono-2026.md` | **2026:** ETH falsa y VP ≠ VNP (OpenAI/Claude), verificación Lean y qué es reutilizable. P vs NP sigue abierto. |
| `notes/09-definiciones-eth-vp-vnp.md` | Definiciones precisas de ETH, VP/VNP, `2^{o(n)}`, circuitos frontera y por qué VP ≠ VNP no implica P ≠ NP. |
| `formalization/` | Primer proyecto Lean/Lake (sin Mathlib): verificar toolchain y esquema Challenge/Solution. |
| `notes/07-registro-de-decisiones.md` | Decisiones, hipótesis de trabajo y registro de intentos. |
| `references.md` | Bibliografía por niveles de fiabilidad. |
| `experiments/` | Laboratorio: solver SAT por enumeración y DPLL, medición de escalado. |

## Cómo trabajar aquí

1. Leer primero `PLAN.md`, `notes/01-definiciones-formales.md` y `notes/08-estado-del-arte-otono-2026.md` (estado 2026).
2. Toda nueva afirmación: etiquetar y citar (primario > libro de texto > divulgación).
3. Todo experimento: script en `experiments/`, semilla fija, salida reproducible en `data/`.
4. Toda idea nueva: registrarla en `notes/07-registro-de-decisiones.md` con su estado
   (idea → formalizada → refutada / abierta / demostrada).

## Fuentes de orientación (no sustituyen a las primarias)

- Clay Mathematics Institute — *P vs NP* (descripción oficial del premio).
- Papadimitriou, *Computational Complexity* (texto canónico).
- Arora & Barak, *Computational Complexity: A Modern Approach* (texto canónico).
- Aaronson, *The Leaps of Reason* (contexto y barreras, divulgación científica seria).

Ver `references.md` para la lista completa y jerarquizada.
