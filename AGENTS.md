# Repository Guidelines

## Project Structure

This repository studies P vs NP through research notes, Lean formalization, and reproducible experiments. Start with `PLAN.md` and the definitions in `notes/01-definiciones-formales.md`.

- `notes/` contains numbered Spanish research notes and the decision log.
- `formalization/` contains the Lean 4 Lake project. Shared definitions, challenge statements, and proofs live in `formalization/Formalization/`.
- `experiments/` contains the Python SAT experiment and its instructions.
- `data/` stores generated results. `references.md` organizes sources by reliability.

## Build and Run

From the repository root, run `python experiments/sat_experiment.py --n-max 18 --trials 5 --seed 42` to reproduce a bounded SAT experiment. The script runs correctness checks before writing `data/sat_scaling.csv`.

From `formalization/`, run `lake exe cache get` to fetch Mathlib artifacts and `lake build` to compile the library. The pinned Lean version is in `lean-toolchain`. The project also documents `bash .github/scripts/comparator-check.sh` for comparing challenge and solution proofs.

## Style and Research Practices

Use descriptive names and follow the surrounding Spanish prose. Number new notes consistently with existing filenames, such as `09-definiciones-eth-vp-vnp.md`. Follow existing Lean module capitalization and Python `snake_case` naming. Keep Python experiments dependency-free where practical.

Label research claims using the categories in `README.md`, and cite primary sources where available. Record new ideas and their status in `notes/07-registro-de-decisiones.md`. Keep empirical observations distinct from proofs.

For the current handoff, read `notes/10-hoja-de-ruta-verificacion.md` and follow its priorities. Record actual verification results in the decision log.

## Testing

Run `lake build` after Lean changes. Keep challenge statements and corresponding solutions aligned. For Python changes, run the experiment with a fixed seed and confirm its built-in checks pass. Review generated CSV changes for reproducibility before committing.

## Commits and Pull Requests

The existing commit uses a Conventional Commits-style prefix, `chore:`. Use a short descriptive subject, such as `docs: clarify SAT experiment`. In pull requests, summarize the change, list verification commands and results, and link relevant notes or issues. Explain any changed research claims or generated data.

## Checkpoint discipline (never leave verified work uncommitted)

Commit and push on every green round. The moment `lake build` returns
EXIT 0 — the same point you already record in
`notes/07-registro-de-decisiones.md` — run `git add -A`, commit with a
Conventional Commits subject naming the round (e.g.
`feat: cook-levin round 16 — compose primitives into encode machine`),
and push the branch (first push: `git push -u origin HEAD`). Verified
proof work must never live only in the working tree: a reboot or an
overwritten file would lose it. If a round ends without EXIT 0, still
commit a WIP checkpoint before ending the turn.
