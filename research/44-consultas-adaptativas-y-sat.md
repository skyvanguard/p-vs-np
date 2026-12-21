# Investigación 44 — Consultas adaptativas y SAT

## Cota por trayectoria

La localidad de [42](42-reducciones-locales-y-distancia.md) puede reemplazarse por árboles de decisión adaptativos para cada bit de salida. Fijar una entrada positiva `x`. Para cada salida `o`, tomar las posiciones consultadas en la trayectoria sobre `x`. Si una inversión de bloque cambia esa salida, el bloque debe contener alguna posición de la trayectoria. En caso contrario, ambas ejecuciones siguen las mismas ramas.

Si cada trayectoria usa a lo sumo `t` consultas, los `b` bloques son disjuntos y las imágenes negativas están a distancia al menos `d` de la imagen positiva, se obtiene `b·d ≤ N·t`. Basta acotar las trayectorias sobre `x`. Para reducciones aleatorizadas, fijar primero la semilla y aplicar [43](43-reducciones-aleatorias-locales.md) a los conjuntos de consultas de esa trayectoria.

## Familia de instancias SAT

Para `z∈{0,1}^m`, usar variables `y_1,…,y_m` y las cláusulas unitarias `y_i` junto con las cláusulas `(¬y_i ∨ L_i)`. El literal `L_i` es `y_i` si `z_i=1` y `¬y_i` si `z_i=0`. La fórmula es satisfacible exactamente cuando todos los bits de `z` son uno. Desde `z=1^m`, cada cambio individual produce una instancia insatisfacible.

En una codificación con posiciones fijas para los signos, cada cambio altera un solo bit de la entrada codificada. Si una reducción a la promesa de [25](25-mcsp-aproximado-uniforme.md) tiene longitud fija `N=2^ℓ` sobre estas entradas, exige `m·⌈N/v⌉ ≤ N·t`, luego `m ≤ v·t`, donde `v=2^⌈√ℓ⌉`. Con error bilateral de a lo sumo `1/3`, la cota es `m ≤ 3v·t`.

Con índices binarios de longitud `Θ(log m)`, la longitud codificada es `L=Θ(m log m)`. Si `N≤poly(L)`, entonces `v=2^{O(√log L)}` y necesariamente `t≥m/(3v)=L^{1-o(1)}` en este régimen. La cota se refiere a consultas de bits por salida, con longitud de salida fijada para la familia. No excluye reducciones de cómputo global ni aporta una separación de P y NP.

## Verificación

`LocalReductionBound.lean` define árboles de consulta y demuestra la igualdad de resultados cuando coinciden las respuestas de la trayectoria, la cota de consultas y `adaptive_bound`. También verifica la equivalencia de satisfacibilidad de la familia de cláusulas mediante `switch_sat_iff`. La longitud de la codificación se analiza aquí por separado. Ejecutar `lake env lean ../research/LocalReductionBound.lean` desde `formalization/`.
