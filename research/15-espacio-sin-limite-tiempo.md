# Investigación 15 — Flujo con espacio pequeño y tiempo sin acotar

## Algoritmo incondicional

Para una tabla de n variables, leer sus N=2ⁿ bits en orden. Guardar un circuito C de a lo sumo s puertas que coincida con el prefijo leído. Inicialmente sirve cualquier constante.

Al recibir el bit en la posición t, enumerar todos los circuitos D de tamaño a lo sumo s. Para cada D, comprobar que D(t) coincide con el bit nuevo y que D(i)=C(i) para cada i<t. Si alguno cumple, guardarlo como nuevo representante. Si ninguno cumple, rechazar. Al terminar, aceptar.

El invariante es que C coincide con todo el prefijo leído. Si existe un circuito para la tabla completa, será candidato en cada paso. Si una búsqueda falla, ningún circuito de tamaño s puede extender el prefijo recibido. El representante final certifica la aceptación.

Con una codificación de puertas por tipo y dos índices, cada circuito ocupa `O(s log(n+s+2))` bits. La enumeración, la evaluación puerta a puerta y los contadores de posiciones pueden implementarse con `O(s log(n+s+2)+n)` bits de trabajo. Basta conservar un número constante de circuitos y un contador de n+1 bits. La entrada solo avanza. Cada actualización puede examinar `2^{O(s log(n+s+2)+log(n+2))}` candidatos y hasta N posiciones por candidato.

## Relación con la magnificación

Para s=⌊2^(αn)⌋ con 0<α<1 fijo, [14](14-comunicacion-lupanov.md) da una cota inferior determinista de espacio `Ω(s log s)` en el corte por mitades. El algoritmo anterior alcanza ese orden sin límite útil para el tiempo de actualización.

La construcción condicional de [07](07-flujo-bajo-p-igual-np.md) evita enumerar todos los circuitos bajo P=NP. Para obtener una separación por magnificación aún se necesita una cota inferior que incorpore el tiempo de actualización. Una cota de espacio de este orden no basta.

## Comprobación

```bash
python -B research/mcsp_representative_check.py
```

El script compara el algoritmo de representantes con la enumeración directa para tablas pequeñas. La cota de espacio describe una implementación con índices compactos y contadores binarios. Los objetos de Python tienen sobrecarga adicional.
