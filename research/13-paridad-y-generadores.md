# Investigación 13 — Paridad como prueba para generadores locales

## Una familia que no sirve como generador pseudoaleatorio

Para construir tablas de circuitos pequeños, una idea es elegir una función aleatoria g de k bits y una aplicación afín L de n bits a k bits, y generar la tabla de f(x)=g(L(x)). Si k<n, esta distribución se distingue de la tabla uniforme con ventaja 1/2 mediante una sola pasada y un bit de memoria.

Escribir una función booleana en su forma algebraica multilineal sobre F₂. La forma de g tiene grado a lo sumo k. Sustituir formas afines no aumenta ese grado y reducir xᵢ²=xᵢ tampoco lo aumenta. Así, f tiene grado menor que n. La suma módulo dos de su tabla es el coeficiente del monomio x₁···xₙ, pues cada monomio de grado menor que n aparece en un número par de entradas. La suma es cero para toda tabla generada. Para una tabla uniforme de longitud 2ⁿ, la paridad es uniforme.

Este argumento vale para cualquier distribución sobre g y L, incluso si ambas se eligen conjuntamente. Una prueba recorre todos los bits con una operación XOR por bit. Por ello esta familia no puede satisfacer el requisito de engañar a máquinas de una cinta de tiempo al menos lineal.

Se puede usar solo un subcubo de dimensión k+1, fijando las demás variables a cero. La restricción conserva grado a lo sumo k y su paridad es cero. En orden binario, los primeros 2^(k+1) bits forman ese subcubo. Basta leer ese prefijo, usando un bit de estado y tiempo O(2^(k+1)) para el XOR. En la distribución uniforme la paridad del prefijo sigue siendo uniforme.

## Extensión y límite

Si cada coordenada de L tiene grado algebraico a lo sumo d y g tiene grado a lo sumo r, la composición tiene grado a lo sumo rd. Cuando rd<n, basta un subcubo de dimensión rd+1. Para escapar de la prueba sobre la tabla completa es necesario que el generador pueda producir alguna tabla de grado n. La condición por sí sola no garantiza pseudorandomicidad.

Una función AND de los n bits ya tiene grado n y circuito pequeño. Su existencia muestra que la paridad de tabla no permite decidir MCSP. El obstáculo afecta a esta construcción de distribución, no establece una cota inferior de tiempo para MCSP.

## Una reparación que también falla

Dividir las variables en k grupos disjuntos de al menos dos bits y usar como Lᵢ el AND del grupo i permite obtener grado n. Sin embargo, L(0)=L(eⱼ)=0 para cualquier vector unitario eⱼ. Por tanto, las dos primeras entradas de la tabla en orden binario coinciden siempre. Una tabla uniforme coincide en esas posiciones con probabilidad 1/2.

El test sigue funcionando si se elige al azar la partición o g. Solo necesita comparar los dos primeros bits. La conclusión se limita a esta familia de AND disjuntos y no cubre mezclas lineales previas u otras compresiones no lineales.

## Verificación finita

```bash
python -B research/mcsp_affine_parity_check.py
```

El script genera ejemplos afines y de AND por grupos, y calcula los coeficientes algebraicos mediante la transformada de Möbius. La demostración anterior cubre cualquier n y k admisibles.

## Próximo objetivo

Estudiar compresiones no lineales que permitan grado n, contabilizar el tamaño del circuito de cada tabla y buscar otros distinguidores de bajo costo. Comparar el modelo con la construcción local de [Cheraghchi et al.](https://doi.org/10.4230/LIPIcs.STACS.2021.23), especialmente el costo de semilla requerido por el umbral pequeño. No se ha construido un generador que alcance ese costo.
