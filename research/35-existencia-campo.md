# Investigación 35 — Existencia del campo y del funcional

## Tamaño del campo

Para cualquier entero `x>1`, existe `m>0` con `x≤2^m<2x`. Basta tomar `m=⌈log₂ x⌉`. El campo `GF(2^m)` tiene ese cardinal y posee un funcional aditivo hacia `ZMod 2` que toma el valor uno. Una coordenada de una base sobre `ZMod 2` proporciona el funcional.

`exists_sized_field` en `research/FieldBias.lean` verifica ambas afirmaciones. Para `x=4ℓv`, con `ℓ,v≥1`, el campo satisface el requisito de sesgo de la nota [34](34-sesgo-campo-finito.md) y tiene menos de `8ℓv` elementos. Por tanto, los pares que indexan los desplazamientos son menos de `(8ℓv)^2`.

## Alcance

La existencia en Lean usa una base elegida clásicamente. La generación uniforme y su coste requieren una representación computable del campo y del funcional. La nota [32](32-conteo-local-mcsp.md) describe la búsqueda de un polinomio irreducible; la prueba de ese algoritmo y de sus costes sigue pendiente.

Verificar desde `formalization/` con `lake env lean ../research/FieldBias.lean`.
