# Investigación matemática

## Prioridad para el agente

La ruta más directa hacia P ≠ NP de esta colección es la magnificación para algoritmos de flujo y MCSP. Empezar por [07](07-flujo-bajo-p-igual-np.md) y [05](05-magnificacion-y-comunicacion.md). La construcción condicional explica el modelo y el protocolo de comunicación descarta una prueba ingenua. No se ha obtenido la cota inferior necesaria.

[06](06-una-cinta-y-umbrales.md) compara la brecha de parámetros en un resultado publicado sobre máquinas de una cinta. Antes de intentar una transferencia, revisar los cuantificadores y los costos de longitud.

[08](08-obstruccion-transferencia-local.md) demuestra una limitación para transferir umbrales mediante circuitos de consulta pequeños y da una cota necesaria sobre sus recursos.

[09](09-relleno-umbrales.md) da una reducción exacta en la dirección inversa y cuantifica el costo de aumentar la longitud.

[10](10-refutadores-y-memorizacion.md) estudia refutadores de testigos y una limitación de la memorización directa. [11](11-formalizacion-circuitos.md) documenta las pruebas Lean de la obstrucción local para circuitos y fórmulas.

[12](12-consultas-y-frontera.md) obtiene una cota de consultas mediante la frontera del conjunto de tablas de circuitos pequeños.

[13](13-paridad-y-generadores.md) identifica un distinguidor lineal para generadores basados en compresión afín.

[14](14-comunicacion-lupanov.md) precisa la comunicación determinista para el corte por mitades mediante síntesis de Lupanov.

[15](15-espacio-sin-limite-tiempo.md) construye un algoritmo de flujo de espacio pequeño con actualización costosa.

[16](16-listas-y-umbrales.md) estudia una reducción con promesa desde listas de soporte pequeño y explica su límite de parámetros.

[17](17-polinomios-y-permutaciones.md) limita los generadores polinómicos sobre campos finitos con cambios de índices públicos.

[18](18-sesgo-y-recurrencias.md) construye una distribución de sesgo pequeño y muestra cómo distinguirla mediante recurrencias.

[19](19-productos-y-complejidad-lineal.md) amplía la construcción con productos y acota su complejidad lineal.

[20](20-combinar-secuencias.md) combina secuencias con una función de paridad impar y analiza sus proyecciones pequeñas.

[21](21-distancia-entre-cabezales.md) cuantifica el costo de simular una entrada separada sobre una sola cinta.

[22](22-paridades-adaptativas.md) acota la distancia frente a árboles adaptativos de consultas de paridad.

[23](23-adivinacion-efectiva.md) deriva un criterio suficiente para separar P y NP a partir de adivinación efectiva.

[24](24-obstaculo-oraculo.md) construye un oráculo que impide relativizar la inclusión usada en ese criterio.

[25](25-mcsp-aproximado-uniforme.md) deriva un criterio de separación mediante MCSP aproximado y circuitos uniformes casi lineales.

[26](26-entradas-esenciales-mcsp.md) da una cota incondicional de entradas necesarias para esa promesa.

[27](27-cotas-dnf-cnf.md) obtiene cotas superpolinómicas para DNF y CNF separadoras.

[28](28-cotas-ac0-mcsp.md) aplica independencia limitada para excluir separadores AC⁰ de tamaño polinómico.

[29](29-cotas-ac0-paridad-mcsp.md) extiende la exclusión a AC⁰[2] mediante funciones seudoaleatorias.

[30](30-cotas-modulos-mcsp.md) trata módulos de una potencia prima mediante un diseño de Nisan–Wigderson.

[31](31-frontera-parametros-mcsp.md) delimita la enumeración casi lineal y la construcción aleatoria con oráculo NP.

[32](32-conteo-local-mcsp.md) elimina la selección aleatoria mediante bloques y conteo local.

[33](33-tiempo-np-mcsp.md) deriva condiciones temporales sobre NP para la construcción local.

[34](34-sesgo-campo-finito.md) y [35](35-existencia-campo.md) verifican en Lean el sesgo y la existencia de los campos usados en los bloques.

[36](36-ac0-cota-cuantitativa.md) amplía la cota de tamaño para profundidad AND/OR constante.

[37](37-arboles-umbrales-mcsp.md) obtiene cotas para árboles e intersecciones de umbrales lineales.

[38](38-ramificacion-una-lectura.md) excluye programas de ramificación de una lectura en orden fijo hasta una anchura cuantificada. Comprobar los casos finitos con `python -B research/mcsp_read_once_check.py`.

[39](39-ramificacion-cualquier-orden.md) amplía la cota de anchura a cualquier orden fijo elegido por el programa.

[40](40-frontera-viva-circuitos.md) traduce la cota a órdenes topológicos con pocos valores vivos.

[41](41-limite-frontera-rejilla.md) muestra el límite de convertir esa frontera en una cota general de tamaño.

## Otras rutas

- [01](01-resolucion-expansion.md) y [04](04-familia-expandente.md) desarrollan cotas conocidas para resolución y una familia probabilística. Son resultados de un modelo restringido.
- [02](02-puente-condicional.md) explica una implicación condicional entre P=NP y cotas de circuitos para EXP.
- [03](03-3sat-y-cotas.md) documenta la conexión entre algoritmos SAT y cotas no uniformes de Williams.

## Comprobaciones

Desde la raíz ejecutar

```bash
python -B research/tseitin_width_check.py
python -B research/mcsp_prefix_check.py
python -B research/mcsp_stream_merge_check.py
python -B research/mcsp_threshold_check.py
python -B research/mcsp_padding_check.py
python -B research/refuter_memorization_check.py
python -B research/mcsp_boundary_check.py
python -B research/mcsp_affine_parity_check.py
python -B research/mcsp_communication_check.py
python -B research/mcsp_representative_check.py
python -B research/mcsp_dictionary_check.py
python -B research/mcsp_polynomial_check.py
python -B research/mcsp_recurrence_check.py
python -B research/mcsp_product_check.py
python -B research/mcsp_combination_check.py
python -B research/mcsp_adaptive_parity_check.py
python -B research/mcsp_sampling_check.py
python -B research/mcsp_essential_check.py
python -B research/mcsp_depth_two_check.py
python -B research/mcsp_ac0_check.py
python -B research/mcsp_design_check.py
python -B research/mcsp_small_size_check.py
python -B research/mcsp_block_count_check.py
python -B research/head_distance_check.py
elan run leanprover/lean4:v4.33.1 lean research/ThresholdCircuit.lean
elan run leanprover/lean4:v4.33.1 lean research/ThresholdFormula.lean
```

Los scripts verifican instancias finitas. Las demostraciones generales y sus hipótesis están en los documentos. Ninguna de estas notas demuestra P ≠ NP. Las formalizaciones locales y la revisión de las fuentes siguen siendo tareas independientes.

Para comprobar el conteo formal de [26](26-entradas-esenciales-mcsp.md), ejecutar `lake env lean ../research/EssentialInputs.lean` desde `formalization/` con Mathlib instalado.

La amplificación finita de [25](25-mcsp-aproximado-uniforme.md) se comprueba con `lake env lean ../research/SamplingAmplification.lean` desde `formalization/`.

[42](42-reducciones-locales-y-distancia.md) limita reducciones a la promesa aproximada mediante bloques sensibles disjuntos y dependencias de salida. Su prueba está en `LocalReductionBound.lean`.

[43](43-reducciones-aleatorias-locales.md) extiende la cota a reducciones aleatorizadas con error en ambos lados y semillas compartidas.

[44](44-consultas-adaptativas-y-sat.md) trata consultas adaptativas por salida y aplica la cota a una familia de instancias SAT.

[45](45-muestreo-simetrico-uniforme.md) combina generadores de correlación con muestreo uniforme para una clase de circuitos simétricos. La deducción usa dos teoremas externos y deja abierta la extensión a `ACC⁰`.

[46](46-muestreo-con-pocas-puertas.md) extiende el muestreo a puertas simétricas y umbral intercaladas bajo un presupuesto de puertas. `python -B research/nw_gate_budget_check.py` comprueba ejemplos de las desigualdades de exponentes.

[47](47-presupuestos-kumar.md) aplica las cotas de Kumar a presupuestos mayores para cada tipo de puerta por separado.

[48](48-paridad-y-aridad-logaritmica.md) construye un muestreador para paridad de conjunciones de aridad logarítmica. Ejecutar `python -B research/parity_log_sampler_check.py` para las comprobaciones finitas.

[49](49-simetria-periodica.md) extiende el muestreador a funciones periódicas del conteo de conjunciones. Ejecutar `python -B research/periodic_symmetric_sampler_check.py`.

[50](50-potencias-primas.md) aplica generadores para polinomios sobre campos primos a conteos módulo potencias primas de aridad fija. Ejecutar `python -B research/prime_power_digits_check.py` para comprobar la reducción de dígitos.

[51](51-modulos-compuestos.md) propone la transferencia a módulos compuestos con el preprint TR26-251. La verificación del texto completo queda pendiente. Ejecutar `python -B research/modular_conjunctions_check.py` para comprobar la reducción algebraica.

[52](52-funciones-de-polinomios.md) construye un muestreador para funciones de varios polinomios binarios. Ejecutar `python -B research/joint_polynomial_sampler_check.py`.

[53](53-obstruccion-semilla-sym.md) da una obstrucción por prefijos para generadores universales de semilla polilogarítmica y precisa cuándo afecta al muestreo sucinto. Ejecutar `python -B research/sym_plus_seed_obstruction_check.py`.
