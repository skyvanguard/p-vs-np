# Investigación 06 — La brecha de parámetros en las cotas de MCSP

## Resultado publicado

Cheraghchi, Hirahara, Myrisiotis y Yoshida (2021) estudian MCSP con una máquina de Turing con una cinta de trabajo y una cinta adicional de entrada de solo lectura y avance único.

Sea N=2^ℓ la longitud de la tabla y s(ℓ) el umbral de puertas. El teorema 1 afirma que existe una constante pequeña μ₁>0 tal que, si MCSP[2^{μ₁ℓ}] no se decide en tiempo O(N^{1.01}) en ese modelo determinista, entonces P ≠ NP. El artículo también lo formula con una cuantificación sobre todas las constantes positivas μ.

Su teorema 2 da una cota de tiempo N^{1.99} incluso para máquinas aleatorizadas con error bilateral, pero usa otro umbral 2^{μ₂ℓ}, con μ₂ cercano a 1. Los autores explican que ese umbral no satisface el requerido por el teorema 1. La diferencia de parámetros impide concluir P ≠ NP.

## Por qué la comparación importa

Para s₁ ≤ s₂, los conjuntos de instancias positivas cumplen MCSP[s₁] ⊆ MCSP[s₂] en cada longitud. Esa inclusión no ordena automáticamente sus complejidades. Un decisor para el conjunto mayor puede aceptar positivos adicionales del menor. Por ejemplo, para ℓ fijo, el umbral que permite cualquier función hace trivial la respuesta afirmativa, mientras que un umbral menor puede requerir distinguir tablas.

Una reducción entre los dos umbrales tendría que preservar las respuestas y respetar la longitud y el tiempo permitido. En particular, una reducción que infle N a N^a cambia el exponente del tiempo simulado. La cota casi cuadrática para el umbral grande no se traslada por mera inclusión.

## Comprobación pequeña

```bash
python research/mcsp_prefix_check.py
```

El script enumera funciones de tres variables obtenibles con AND, OR y NOT y hasta tres puertas. Comprueba el protocolo de la investigación 05 para las 256 tablas, cortadas por la mitad. Los tamaños de los conjuntos positivos son 5, 14, 40 y 84. Es una comprobación finita del protocolo, sin evidencia de una cota asintótica para la máquina de una cinta.

## Objetivo de investigación

1. Reconstruir el modelo de máquina y la reducción del teorema 1 con sus constantes.
2. Estudiar la demostración del teorema 2 e identificar dónde necesita μ próximo a 1.
3. Evaluar si una reducción de umbral puede conservar el exponente necesario. Documentar sus costos de longitud y de simulación antes de proponer una cota.
4. Comparar cualquier propuesta con el obstáculo de comunicación de la investigación 05.

## Fuente

M. Cheraghchi, S. Hirahara, D. Myrisiotis y Y. Yoshida, [One-Tape Turing Machine and Branching Program Lower Bounds for MCSP](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2021.23), STACS 2021, teoremas 1 y 2. Los parámetros y el modelo se tomaron del enunciado publicado.
