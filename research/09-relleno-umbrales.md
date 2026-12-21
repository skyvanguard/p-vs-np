# Investigación 09 — Relleno exacto en la dirección inversa

## Reducción

Para el mismo modelo de circuitos de la investigación 08, sea f una función de n variables. Definir g(x,z)=f(x), donde z contiene k variables adicionales que no se usan. Entonces C(g)=C(f).

La desigualdad C(g) ≤ C(f) se obtiene reutilizando el circuito de f. Para la inversa, fijar las variables z a cero en un circuito de g. Las constantes son gratuitas en este modelo y el circuito resultante calcula f sin aumentar el número de puertas.

En particular, si s₁(m)=floor(2^{m/4}) y s₂(n)=floor(2^{n/2}), tomar m=2n. La transformación de la tabla de f en la tabla de g de 2n variables reduce MCSP[s₂] a MCSP[s₁]. Los umbrales coinciden exactamente. La tabla resultante mide N² bits para N=2^n.

## Costo y límite

La transformación explícita puede escribirse en tiempo polinómico en N con memoria de acceso adecuado. Debe escribir N² bits. Por ello una cota de tiempo N^{1.99} para el problema original no se transfiere directamente a una cota superlineal en la entrada ampliada.

En general, si un problema de longitud N se reduce a longitud N^c, el tiempo de un algoritmo de exponente d en el destino se convierte en N^{cd}, más el costo de la reducción y la simulación. Si c ya supera el exponente de la cota original, esta comparación no da una cota útil. En una máquina de una cinta hay que contabilizar además el costo de acceso y copia.

La dirección inversa, de umbral pequeño a grande con este relleno, falla. La investigación 08 explica por qué las transformaciones locales pequeñas no resuelven el problema.

## Comprobación finita

```bash
python -B research/mcsp_padding_check.py
```

El script enumera las 16 funciones de dos variables, las eleva a cuatro variables y verifica los umbrales de cero a dos puertas. La prueba general es el argumento de restricción anterior.
