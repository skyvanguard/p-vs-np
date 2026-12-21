# Investigación 42 — Localidad y distancia en reducciones

## Cota necesaria

Considerar una reducción `G : {0,1}^M → {0,1}^N` a la promesa de [25](25-mcsp-aproximado-uniforme.md). Para una entrada positiva `x`, su imagen tiene un circuito de tamaño a lo sumo `s`. Supongamos que hay `b` bloques disjuntos de posiciones de entrada tales que cambiar todos los bits de cualquiera de ellos produce una entrada negativa. Las imágenes negativas están a distancia de Hamming al menos `d` de toda tabla con circuito de tamaño a lo sumo `s`.

Para cada salida `o`, sea `R_o` un conjunto de entradas que determina ese bit de `G`. Sea `D_j` el conjunto de salidas que cambian al invertir el bloque `B_j`. Entonces

`b·d ≤ Σ_o |R_o|`.

En particular, si cada salida depende de como máximo `t` entradas, `b·d ≤ N·t`. Para paridad sobre `M` bits se pueden tomar los `M` bloques unitarios en cualquier entrada positiva. Con `d = ⌈N/v⌉` y `v>0`, resulta `M ≤ v·t`. Una proyección, con `t=1`, no puede servir para `M>v`.

## Demostración

Cada `D_j` tiene al menos `d` elementos por la promesa y la distancia a `G(x)`. Si `o∈D_j`, entonces `R_o` intersecta `B_j`, pues de otro modo el bit no cambiaría. Para una salida fija, las intersecciones con bloques distintos usan entradas distintas. Por tanto esa salida aparece en a lo sumo `|R_o|` conjuntos `D_j`. Contar los pares `(j,o)` por ambos índices da la desigualdad.

## Alcance y literatura

La cota se refiere a dependencias de bits de la reducción. No excluye reducciones globales, adaptativas o que tengan otra promesa. Tampoco da una cota inferior para circuitos separadores generales. La localidad de reducciones a MCSP ya tiene antecedentes en [Murray y Williams, *On the (Non) NP-Hardness of Computing Circuit Complexity*](https://www.theoryofcomputing.org/articles/v013a004/). Su noción de proyección computable en tiempo acotado difiere de la dependencia de coordenadas usada aquí. Véase también [Chen et al., *Beyond Natural Proofs: Hardness Magnification and Locality*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2020.70) para la barrera de localidad en magnificación.

La prueba combinatoria y el paso de dependencia a intersección están formalizados en `LocalReductionBound.lean`. Ejecutar `lake env lean ../research/LocalReductionBound.lean` desde `formalization/`.
