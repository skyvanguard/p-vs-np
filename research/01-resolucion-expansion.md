# Investigación 01 — Resolución, expansión y el límite de una cota

## Propuesta

Formalizar una versión acotada del argumento de anchura para fórmulas de Tseitin sobre grafos conectados. El objetivo es reproducir un resultado conocido y medir exactamente qué modelo queda acotado. No constituye una separación de P y NP.

La relación tamaño–anchura procede de Ben-Sasson y Wigderson. CSLib Frontier ya documenta una formalización de esa relación. Conviene comprobar la compatibilidad de versiones antes de incorporar una dependencia. La disponibilidad de su documentación no garantiza compatibilidad con el Lean local.

## Enunciado y demostración

Sea G un grafo finito, simple y conectado con n ≥ 4 vértices. Cada arista e tiene una variable booleana x_e. A cada vértice v se asigna una carga b_v ∈ {0,1}, de paridad total impar. La restricción P_v exige que el XOR de las variables incidentes a v sea b_v. Se codifica cada P_v en CNF excluyendo cada asignación local que incumple la paridad.

Sea F la conjunción de esas cláusulas. Sea δ(U) el conjunto de aristas con exactamente un extremo en U. Definimos h como el mínimo de |δ(U)| entre conjuntos con n/3 ≤ |U| ≤ 2n/3.

**Resultado [TEOREMA]** Toda refutación de F por resolución ordinaria tiene una cláusula de anchura al menos h. La anchura cuenta variables distintas en una cláusula no tautológica.

1. El sistema completo es inconsistente porque cada arista aparece dos veces al sumar las ecuaciones módulo 2. Todo subconjunto propio de restricciones de vértices es satisfacible. Para verlo, elegir una raíz fuera del subconjunto y un árbol generador. Asignar cero a las aristas fuera del árbol y procesar los vértices desde las hojas hacia la raíz. En cada vértice distinto de la raíz se puede elegir la arista al padre para cumplir su ecuación. Esto satisface incluso todas las ecuaciones salvo la raíz.
2. Para una cláusula C, sea μ(C) el mínimo número de restricciones P_v que juntas implican C. Está definido porque el sistema completo es inconsistente. Una cláusula inicial tiene μ ≤ 1 y la cláusula vacía tiene μ = n. Si C es un resolvente de A y B, entonces μ(C) ≤ μ(A) + μ(B), por la corrección de resolución.
3. En una refutación, tomar la primera cláusula con μ ≥ n/3. No es inicial para n ≥ 4. Sus padres tienen μ < n/3, de modo que μ(C) < 2n/3. Si se permite debilitamiento, este no aumenta μ.
4. Elegir un conjunto U mínimo que implique C. Para cada e ∈ δ(U), sea u su extremo en U. Por minimalidad existe una asignación que satisface las restricciones de U salvo la de u y falsifica C. Necesariamente incumple P_u. Si C no contiene x_e, invertir x_e preserva C y todas las restricciones de U salvo P_u, que pasa a cumplirse. Esto contradice que U implique C. Por tanto todas las variables de δ(U) aparecen en C y su anchura es al menos |δ(U)| ≥ h.

Con grado máximo d, la CNF inicial tiene anchura a lo sumo d y N = |E| variables. La cota tamaño–anchura de Ben-Sasson y Wigderson implica una cota de tamaño exp(Ω((h−d)²/N)) cuando h−d crece y supera los términos aditivos constantes. En familias de grado acotado con h = Ω(n) y N = Θ(n), se obtiene tamaño exp(Ω(n)). El resultado exige demostrar la expansión de la familia elegida.

## Comprobación finita

Ejecutar desde la raíz con Python 3

```bash
python research/tseitin_width_check.py
```

La ejecución local produjo

```text
K4: vertices=4, edges=6, middle_cut=4
cube: vertices=8, edges=12, middle_cut=4
Petersen: vertices=10, edges=15, middle_cut=5
K4 width 3: refutable=False
K4 width 4: refutable=True
```

El script enumera cortes y usa eliminación de Gauss sobre F₂ para verificar inconsistencia y satisfacibilidad al retirar cada ecuación. Para K4 satura resolución sin tautologías hasta anchura 3 o 4. Estas comprobaciones son ejemplos finitos y no prueban el teorema general.

## Qué limita esta línea

Las ecuaciones de Tseitin se deciden eficientemente con eliminación sobre F₂. La dificultad para resolución coexiste con un algoritmo polinómico para esta familia. La cota no excluye algoritmos generales ni prueba NP ≠ coNP. Una cota para un sistema de pruebas concreto tampoco se transfiere automáticamente a sistemas más fuertes.

## Trabajo para el agente

1. Una vez estabilizado `lake build`, definir el modelo finito de resolución y demostrar su corrección semántica.
2. Formalizar el lema de corte del paso 4 y probar la propiedad de satisfacibilidad de subconjuntos mediante un árbol generador.
3. Formalizar el argumento de la primera cláusula con μ ≥ n/3. Usar aritmética entera para evitar redondeos ambiguos.
4. Evaluar reutilización de CSLib para tamaño–anchura. Mantener este paso separado de la prueba de expansión de una familia concreta.
5. Si se busca avanzar hacia P vs NP, registrar explícitamente el obstáculo de pasar de resolución a modelos generales. No atribuir novedad a esta cota conocida.

## Fuentes

- E. Ben-Sasson y A. Wigderson, [Short Proofs Are Narrow—Resolution Made Simple](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf), secciones 3, 4.1 y 6.1.
- [CSLib Frontier, SizeWidth](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Resolution/SizeWidth.html), enunciados formalizados y referencias.
- A. de Colnet y S. Mengel, [Characterizing Tseitin-formulas with short regular resolution refutations](https://arxiv.org/abs/2103.09609), conexión con treewidth para resolución regular. Es un modelo distinto de la resolución general.
