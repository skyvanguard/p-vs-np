# Investigación 29 — Cotas AC⁰[2] para MCSP aproximado

## Resultado mediante funciones seudoaleatorias

La promesa de [25](25-mcsp-aproximado-uniforme.md) no tiene separadores AC⁰[2] de tamaño polinómico en `N`, aun sin exigir uniformidad. AC⁰[2] admite puertas de paridad de fan-in ilimitado además de las de AC⁰. El argumento usa el teorema 4.6 del preprint de [Chattopadhyay, Hatami, Lee, Lovett, Tal y Viola](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/). Esta aplicación depende de ese resultado externo.

## Reducción

Fijar una profundidad `D` y un exponente `c`. Supongamos que existe un separador `C` de profundidad `D` y tamaño `N^c` para `N=2^ℓ`. Convertirlo en un circuito con oráculo `f:{0,1}^ℓ → {0,1}` que consulta los `N` índices en orden y aplica `C` a las respuestas. Su tamaño es a lo sumo `N^c+O(Nℓ)` y su profundidad es constante. Las constantes y los índices se fijan en el circuito.

El teorema citado proporciona, para esa profundidad y ese tamaño, una familia `f_a` que engaña al circuito con error `1/3` frente a una función uniforme. La longitud de la clave es `log^{O(1)}(ℓ m)` para tamaño `m` polinómico en `N`. La sección 4.4 indica que evaluar un bit requiere tiempo polinómico en la longitud del índice y de la clave. Por tanto, para `D,c` fijos, cada `f_a` tiene un circuito de fan-in dos de tamaño `ℓ^{O(1)}` al fijar la clave y compilar la evaluación. Las constantes pueden depender de `D,c`.

Para `ℓ` suficientemente grande, ese tamaño es menor que `s=2^⌈√ℓ⌉`. Toda tabla generada pertenece a YES y `C` la acepta. Una tabla uniforme pertenece a NO salvo con probabilidad a lo sumo `2^(q−N)(N+1)^d`, usando `q,d` de la nota 25. Esta cota tiende a cero. Como `C` rechaza NO, la diferencia de aceptación tiende a uno, en contradicción con el error `1/3`.

## Alcance

El argumento excluye cada profundidad y exponente constantes por separado. La evaluación local de la clave es indispensable. Una garantía de tiempo polinómico en la longitud de la tabla completa no bastaría para asegurar circuitos pequeños sobre `ℓ` bits.

La paridad y las puertas AND y OR de profundidad constante siguen siendo un modelo restringido. Para circuitos generales, la nota 25 exige una cota que este argumento no proporciona. No se obtiene P ≠ NP.
