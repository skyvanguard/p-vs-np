# Laboratorio experimental: SAT / 3-SAT

## Qué es

`sat_experiment.py` (solo biblioteca estándar de Python) compara dos
algoritmos exactos sobre 3-SAT aleatorio:

1. **Enumeración exhaustiva** (fuerza bruta): comprueba las `2^n`
   asignaciones en orden.
2. **DPLL** con propagación de unidades: divide y vencerás con
   detección de conflictos y propagación, heurística de variable
   más frecuente.

Mide satisfacibilidad, nodos/decisiones/propagaciones y tiempo, y
guarda los resultados en `../data/sat_scaling.csv`.

## Qué NO es

- **No es una prueba** de nada sobre P vs NP. Mide comportamiento de
  dos algoritmos concretos en instancias aleatorias de tamaños
  pequeños (`n ≤ 20`). Los resultados asintóticos no se pueden
  extrapolar desde aquí. Ver `../PLAN.md`, Fase 4.
- La transición de fase observada (si aparece) es un fenómeno
  `[HEURÍSTICA]` / empírico de instancias aleatorias, no un teorema
  sobre la complejidad de SAT en general.

## Uso

```bash
python3 experiments/sat_experiment.py
python3 experiments/sat_experiment.py --n-max 18 --trials 5 --seed 42
```

Salida: tabla por consola + `data/sat_scaling.csv` con una fila por
`(n, ratio, trial)` y columnas de resultado de ambos algoritmos.

## Pruebas de corrección

El script incluye autocomprobaciones (instancias conocidas y
concordancia fuerza-bruta vs. DPLL en instancias aleatorias
pequeñas). Si alguna falla, aborta antes de medir.
