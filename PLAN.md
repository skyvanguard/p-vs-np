# Plan de investigación: P vs NP

> **Próxima iteración:** seguir `notes/10-hoja-de-ruta-verificacion.md` antes de añadir nuevas formalizaciones. La revisión local del 21 de diciembre detectó un fallo de compilación y límites en los modelos de complejidad.

**Objetivo:** construir, en este directorio, una base investigadora sólida y
auditable sobre P vs NP: definiciones formales correctas, el mapa completo
de lo demostrado, las barreras que limitan cualquier futura prueba, y un
laboratorio experimental que genere intuición verificable. La resolución
del problema es el horizonte; **no** un entregable prometido en un plazo.

## 1. Alcance honesto

- P vs NP lleva más de 50 años abierto y es uno de los 7 Millennium Prize
  Problems. No se conoce ninguna demostración publicada y aceptada de
  `P = NP` ni de `P ≠ NP`. `[ABIERTO]`
- Una investigación seria puede: (a) dominar la teoría, (b) mapear barreras
  y estrategias, (c) generar evidencia experimental sobre el comportamiento
  de algoritmos, (d) formalizar resultados conocidos, (e) explorar
  direcciones no triviales con disciplina de falsación. No puede: prometer
  una resolución, ni aceptar preprints sin verificación, ni inferir una
  separación de datos de escalado en tamaños pequeños.
- La mayoría de la evidencia informal (dificultad práctica de SAT, base de
  la criptografía de clave pública, ausencia de algoritmos rápidos tras
  décadas de búsqueda) favorece la intuición `P ≠ NP`. `[HEURÍSTICA]`
  Eso **no** es una prueba y debe mantenerse separado del plano deductivo.

## 2. Preguntas de investigación (en orden)

1. **Formalización.** ¿Podemos enunciar P, NP y la NP-completitud sin
   ambigüedad de codificación y de modelo de cómputo? *(Fase 1)*
2. **Mapa de lo demostrado.** ¿Qué separaciones e inclusiones conocemos
   sin condiciones? *(Fase 1)*
3. **Barreras.** ¿Qué propiedades debe tener necesariamente cualquier
   prueba exitosa, dada la relativización, natural proofs y
   algebrización? *(Fase 2)*
4. **Estrategias.** ¿Qué rutas (circuitos, complejidad de pruebas,
   algebraica, estructural) sobreviven a las barreras y qué subresultados
   parciales son alcanzables? *(Fase 3)*
5. **Intuición computacional.** ¿Cómo escala realmente la búsqueda en
   SAT/3-SAT y qué nos enseña (y qué no) sobre la dificultad? *(Fase 4)*
6. **Formalización verificable.** ¿Podemos reproducir, idealmente en un
   asistente de pruebas, algún resultado fundacional (p. ej. un fragmento
   de Cook–Levin o de la jerarquía del tiempo)? *(Fase 5, opcional)*

## 3. Fases, entregables y criterios de salida

### Fase 0 — Encendido (esta sesión)
- [x] Reconocer carpeta vacía; verificar estado del arte con fuentes primarias.
- [x] Crear estructura, `README.md`, este `PLAN.md`, notas fundacionales, bibliografía y experimento inicial.
- **Salida:** un investigador nuevo puede orientarse en menos de 30 minutos y ejecutar el experimento.

### Fase 0.5 — Absorber el otoño 2026 (inmediata)
- [x] Verificar en fuentes primarias: ETH falsa (OpenAI 25-oct, Claude 27-oct),
      VP ≠ VNP (Anthropic 23-nov, OpenAI 23–24-nov), 3SUM/BPL y auditoría de los Ten Advances.
- [x] Documentar en `notes/08-estado-del-arte-otono-2026.md` con nivel de verificación por claim.
- [x] Añadir definiciones precisas de ETH, VP/VNP y `2^{o(n)}` a `notes/09-definiciones-eth-vp-vnp.md`.
- [x] Instalar Lean/elan (4.5.0 / Lean 4.37.1, 'stable') y crear proyecto Lake mínimo
      sin Mathlib en `formalization/`: `lake build` desde limpio OK; P ⊆ NP por verificadores
      probado sin axiomas. Pendiente: decidir Mathlib y separar Challenge/Solution.
- [x] Mathlib v4.33.1 + stack (Batteries, Qq, aesop, proofwidgets, Cli)
      y segundo kernel (Go 1.27.5, Rust 1.100.1, comparator + nanoda).
- [x] **Ronda 1 (objetivo autónomo): SAT → 3-SAT formalizado y
      verificado por nanoda** (`sat_iff_3cnf`, `comparator-sat3sat.json`
      PASS). Siguiente: 3-SAT → CLIQUE o Cook–Levin, o formalizar ETH.
- **Salida:** distinguir ETH, VP ≠ VNP y P vs NP en 10 minutos, con la verificación pendiente de cada uno explícita.

### Fase 1 — Fundamentos (próxima)
- Formalizar primero **ETH** (enunciado corto, con formalización de referencia en Lean)
  y luego releer y anotar Cook (1971) y Karp (1972); completar el bosquejo de
  Cook–Levin con el tableau de configuración paso a paso.
- Formalizar las definiciones de `notes/01` hasta que no quede ambigüedad
  sobre codificación, verificadores y reducciones.
- **Salida:** `notes/01` y `notes/03` marcados como revisados; lista de
  problemas NP-completos con reducción explícita para al menos 5 casos.
- **Criterio de falsación:** si una definición admite dos lecturas
  distintas, se corrige antes de avanzar.

### Fase 2 — Barreras de prueba
- Resúmenes fieles de Baker–Gill–Solovay (1975), Razborov–Rudich (1993/94)
  y Aaronson–Wigderson (2009), cada uno con: enunciado, idea de la
  construcción, y corolario "qué técnicas quedan excluidas".
- **Salida:** `notes/04` completo; tabla de "propiedad de la técnica × barrera".
- **Criterio:** ninguna estrategia de la Fase 3 puede contradecir una barrera
  sin explicitar cómo la elude.

### Fase 3 — Estrategias vivas
- Análisis por familia: cotas inferiores de circuitos, complejidad de
  pruebas (resolución, álgebra), complejidad aritmética, métodos
  probabilísticos/conteo, espacio y cuántica como contexto.
- Para cada familia: mejor resultado conocido, distancia a `P ≠ NP`,
  subobjetivo alcanzable.
- **Salida:** `notes/05` con veredicto por familia (viable / parcial /
  bloqueada por barrera / abierta).

### Fase 4 — Laboratorio experimental
- Solver DPLL con propagación de unidades + heurísticas; comparación con
  enumeración exhaustiva en instancias aleatorias de 3-SAT.
- Medir: nodos, backtracks, tiempo vs. `n` (variables) y densidad `m/n`;
  localizar la región de transición de fase `[HEURÍSTICA]`.
- **Salida:** `experiments/` reproducible, `data/*.csv` versionados,
  informe que separa claramente lo medido de lo extrapolado.
- **Prohibido:** extrapolar a un límite inferior teórico desde tamaños
  `n ≤ 30`. El experimento genera intuición, no pruebas.

### Fase 5 — Formalización (opcional, si la Fase 1 lo permite)
- Elegir un fragmento: jerarquía del tiempo, o un caso concreto de
  reducción (SAT → 3-SAT). Implementar en Lean 4 (u otro asistente) con
  definiciones explícitas; documentar dependencias.
- **Salida:** proyecto compilable + mapa definición ↔ nota.

### Fase 6 — Síntesis
- Documento único de estado: qué se sabe, qué se sospecha, qué rutas
  quedan, qué haría falta para avanzar. Revisión adversarial: buscar
  contraejemplos a cada afirmación "obvia".

## 4. Reglas de evidencia (obligatorias)

1. **Jerarquía de fuentes:** artículo primario revisado > libro de texto
   canónico > preprint con verificación independiente > divulgación.
   Los preprints de "resolución" (hay docenas, la mayoría defectuosos)
   se registran solo como `[ABIERTO]` / no verificados, nunca como hechos.
2. **Etiquetado:** `[TEOREMA]` / `[CONJETURA]` / `[ABIERTO]` /
   `[HEURÍSTICA]` / `[BARRIERA]` en cada afirmación no trivial.
3. **Reproducibilidad:** todo número experimental debe regenerarse con un
   comando y una semilla documentados.
4. **Registro:** toda idea, intento o refutación entra en
   `notes/07-registro-de-decisiones.md`, incluidos los callejones sin salida.
5. **Sin afirmaciones de "prueba"** basadas en: dificultad práctica,
   analogías, conteo ingenuo, ni resultados de tamaños pequeños.

## 5. Riesgos y falsos caminos conocidos

| Riesgo | Señal de alerta | Mitigación |
|---|---|---|
| "Resolución" de preprint defectuosa | Prueba que no cita barreras | Fase 2 antes de evaluar cualquier idea |
| Confundir `NP` con "difícil en la práctica" | Ejemplos anecdóticos | Definiciones formales de la Fase 1 |
| Extrapolar escalado experimental | `n` pequeño → conclusión asintótica | Fase 4: solo intuición, con advertencias |
| Ignorar la codificación | Cambios de representación alteran "polinómico" | Codificación fija y explícita en `notes/01` |
| Optimismo sin falsación | Solo se guardan ideas que "suenan" | Registro de refutaciones en `notes/07` |

## 6. Qué significaría "avanzar" (sin resolver)

- Dominio demostrable de los fundamentos y de las tres barreras.
- Un mapa de estrategias con veredictos justificados.
- Laboratorio SAT/DPLL reproducible con análisis honesto.
- (Opcional) Primer fragmento formalizado.
Todo eso es valor real aunque `P vs NP` siga abierto — como ha ocurrido
durante 50 años de investigación productiva en el área.
