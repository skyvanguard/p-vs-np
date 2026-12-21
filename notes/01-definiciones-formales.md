# 01 — Definiciones formales

> Estado: **borrador fundacional (Fase 1 en curso)**. Toda afirmación
> marcada `[TEOREMA]` proviene de la teoría estándar; los detalles de
> prueba se completarán al releer las fuentes primarias (Fase 1).
> Regla: si una definición puede leerse de dos maneras, es un defecto
> que hay que corregir, no una ambigüedad aceptable.

## 0. Por qué empezar por aquí

"Polinómico" y "fácil de verificar" son intuitivos, pero P vs NP es
una afirmación **asintótica sobre modelos formales**, no sobre
experiencia práctica. Sin fijar codificación, modelo y cuantificadores,
cualquier "prueba" es literatura. Este archivo fija el terreno.

## 1. Problemas de decisión, instancias y codificación

- Un **problema de decisión** es un conjunto `L ⊆ {0,1}*`: dados una
  cadena de entrada `x`, decidir si `x ∈ L` (sí) o `x ∉ L` (no).
- La **longitud** `n = |x|` es la única variable de la que depende el
  coste asintótico. La **codificación** (cómo se representa una instancia
  abstracta como cadena binaria) debe ser *eficiente*: la longitud de la
  codificación debe ser polinómica en el tamaño natural de la instancia.
  `[TEOREMA / convención estándar]`
- Consecuencia: si cambiamos a una codificación exponencialmente más
  corta (p. ej., listar un grafo por su matriz de adyacencia frente a
  enumerar subconjuntos), "tiempo polinómico" cambia de significado.
  Por eso, en todo argumento de este proyecto, la codificación va
  explícita. El abuso más común en pseudo-pruebas es esconder un coste
  exponencial en la codificación.

## 2. Máquinas de Turing y tiempo de ejecución

- Modelo base: máquina de Turing de cinta (determinista o no
  determinista). `[TEOREMA]` La clase P (y NP) es **independiente del
  modelo razonable**: máquinas de cinta múltiple, RAM de acceso aleatorio,
  circuitos uniformes dan las mismas clases (con factores polinómicos
  de conversión). Esto se demuestra, no se asume.
- El **tiempo de ejecución** `T_M(x)` es el número de pasos hasta
  aceptar/rechazar. Una máquina se ejecuta en **tiempo polinómico** si
  existe `k` tal que `T_M(x) = O(|x|^k)` para toda `x`.
- `DTIME(t(n))` / `NTIME(t(n))`: conjuntos decidibles por una máquina
  determinista / no determinista en tiempo `O(t(n))`.

## 3. P

`P = ⋃_{k ≥ 1} DTIME(n^k)` `[TEOREMA / definición]`

Un problema está en P si existe un algoritmo determinista que lo decide
en tiempo polinómico en la longitud de la entrada. Ejemplos canónicos
en P: probar primalidad (AKS, 2004), ordenación, alcanzabilidad en
grafos, correspondencia de patrones. `[TEOREMA]`

## 4. NP: dos definiciones equivalentes

### 4.1 Vía máquinas no deterministas

`NP = ⋃_{k ≥ 1} NTIME(n^k)` `[TEOREMA / definición]`

La máquina no determinista *adivina* una rama de cómputo (una elección
en cada paso no determinista) y acepta si **alguna** rama acepta en
tiempo polinómico. La no determinismo modela búsqueda con adivinación
perfecta, no paralelismo ni aleatoriedad.

### 4.2 Vía certificados y verificadores

Un problema `L` está en NP si existe un **verificador polinómico**
`V(x, w)` y una cota polinómica `p(|x|)` tal que:

- Si `x ∈ L`, existe un **certificado** `w` con `|w| ≤ p(|x|)` y
  `V(x, w)` acepta en tiempo polinómico.
- Si `x ∉ L`, **ningún** `w` hace que `V(x, w)` acepte.

`[TEOREMA]` Las definiciones 4.1 y 4.2 son equivalentes. La de
verificadores es la útil para la práctica: "fácil de comprobar" =
existe certificado corto verificable en tiempo polinómico.

- **NP completo** (en el sentido de "completos", no de "fáciles"):
  "fácil de verificar" pero, si P ≠ NP, no fácil de resolver. El
  vocabulario es engañoso; la formalización lo deshace.

## 5. Reducciones polinómicas

Una reducción **many-one** (de Karp) de `A` a `B` es una función
computable en tiempo polinómico `f` tal que:

`x ∈ A  ⟺  f(x) ∈ B`  para toda `x`.

`[TEOREMA]` Si `A` se reduce a `B` y `B ∈ P`, entonces `A ∈ P`
(componer la reducción con el algoritmo de `B`). Si `A` se reduce a
`B` y `A ∈ NP`, entonces `B ∈ NP` si además la reducción preserva
certificados (caso típico cuando `f` es polinómica y se puede invertir
en el verificador; se verifica caso a caso).

- Las reducciones **Turing** (Cook) son más generales (varias llamadas
  al oráculo); en NP, las reducciones many-one bastan para definir la
  completitud estándar, pero conviene no confundirlas.
- **Dirección:** "A se reduce a B" significa que B es *al menos tan
  difícil* como A. Invertir la flecha es el error clásico de las
  pseudo-pruebas.

## 6. La pregunta, sin adornos

`P ⊆ NP` `[TEOREMA]` (un algoritmo determinista es un caso particular
de no determinista, o: la propia entrada sirve como certificado
trivial). La pregunta abierta es si la inclusión es estricta:

- `P = NP`: todo problema verificable en tiempo polinómico es
  decidible en tiempo polinómico. `[ABIERTO]`
- `P ≠ NP`: existe al menos un problema en `NP \ P`. `[ABIERTO]`

**Corolario inmediato** `[TEOREMA]`: si un solo problema NP-completo
está en P, entonces `P = NP` (por reducciones). Y, equivalentemente,
demostrar `P ≠ NP` equivale a demostrar que un solo problema
NP-completo no está en P.

## 7. Otros cuantificadores que aparecen después

- **coNP**: problemas cuyo *complemento* está en NP ("todos los
  certificados fallan"). `P ⊆ coNP` `[TEOREMA]`; `NP ⊆ coNP` sería
  equivalente a `coNP ⊆ NP`... y `NP = coNP` también es `[ABIERTO]`
  (y se conjetura que es falso; además, `NP = coNP` implicaría
  resultados estructurales fuertes, p. ej. que los problemas
  NP-completos son también coNP-completos).
- **Jerarquía polinómica (PH)**: alternancias de cuantificadores
  existenciales/universales sobre verificadores polinómicos:
  `Σ_1 = NP`, `Σ_2 = NP^{NP}`, etc. Si PH colapsa, hay consecuencias
  no triviales (p. ej., `NP = coNP` implica colapso a `Σ_2`).
  `[TEOREMA]`

## 8. Advertencias de uso

1. "Tiempo polinómico" es asintótico: `O(n^{100})` es P y en la
   práctica es imposible. P no captura "factible".
2. La aleatoriedad (RP, BPP) es una extensión distinta; no debe
   confundirse con NP. `NP ∩ RP`... etc., queda para la Fase 3.
3. La codificación y el modelo deben declararse en cada teorema.
   En este proyecto, el modelo por defecto es la máquina de Turing de
   cinta múltiple y la codificación es la "natural" (matriz de
   adyacencia, lista de cláusulas, etc.), salvo indicación contraria.

## Referencias

- Cook, *The Complexity of Theorem-Proving Procedures*, STOC 1971.
- Arora & Barak, *Computational Complexity*, Cap. 1–2.
- Papadimitriou, *Computational Complexity*, Cap. 7–9.
