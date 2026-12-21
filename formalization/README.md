# formalization — proyecto Lean/Lake con Mathlib (Fase 0.5, cerrado)

## Stack instalado y verificado (2026-12-20)

- **Lean 4.33.1** (elan 4.5.0, fijado en lean-toolchain). Se bajó de
  4.37.1 a 4.33.1 a propósito: es la versión de anthropics/formal-math
  y la única con release de lean4export compatible para el segundo
  kernel (ver abajo).
- **Mathlib v4.33.1** (commit 0df444a360ea) en lakefile.toml, con su
  stack completo resuelto en lake-manifest.json: batteries, Qq,
  aesop, proofwidgets, plausible, LeanSearchClient, importGraph, Cli.
- Caché de oleans precompiladas: descargado (8690 archivos),
  lake exe cache get sin descargas pendientes.
- Verificación de segundo kernel: Go 1.27.5 (~/go-sdk), Rust/cargo
  1.100.1 (rustup, ~/.cargo), jq 1.7, y el script
  .github/scripts/comparator-check.sh (de anthropics/formal-math).

## Estado verificado

- lake build (Formalization.Challenge, .Solution, .Basic,
  .MathlibSmoke): OK.
- Challenge.lean: enunciado con un único sorry intencional.
- Solution.lean: prueba sin sorry y sin axiomas (#print axioms).
- comparator.json: PASS — "Your solution is okay!": nanoda kernel y
  kernel por defecto de Lean aceptan la solución; enunciado de
  Challenge y Solution coinciden; solo axiomas estándar permitidos.
- MathlibSmoke.lean: usa Mathlib.Tactic y análisis
  (Real.log_exp); solo los axiomas estándar
  propext, Classical.choice, Quot.sound.

## Estructura (patrón Challenge/Solution)

- Formalization/Definitions.lean: definiciones compartidas
  (Instance, Language, polyBound, Verifier, InNP).
- Formalization/Challenge.lean: enunciado sin prueba (archivo de
  confianza; nada lo importa).
- Formalization/Solution.lean: la misma afirmación demostrada.
- Formalization/Basic.lean: lemas auxiliares. Formalization.lean:
  raíz de la biblioteca. comparator.json: configuración del
  segundo kernel, junto al lakefile.

## Comandos

    export PATH="$HOME/.elan/bin:$HOME/go/bin:$HOME/.cargo/bin:$PATH"
    cd formalization
    lake exe cache get          # oleans precompiladas (una vez)
    lake build                  # biblioteca
    bash .github/scripts/comparator-check.sh   # segundo kernel (nanoda)

## Siguiente paso

Primer objetivo formalizable de verdad: la reducción SAT → 3-SAT
(notes/03), que no necesita análisis. Después, ETH (límite, o(n))
con Mathlib ya disponible.
