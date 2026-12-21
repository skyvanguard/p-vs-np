# Investigación 10 — Refutadores de circuitos y el costo de aprender

## Punto de partida

Pich y Santhanam estudian conexiones entre cotas para Extended Frege y cotas de circuitos generales. Sus resultados requieren hipótesis de testigos y, en ciertos casos, demostraciones en aritmética acotada. La corrección semántica de un programa no proporciona automáticamente una prueba corta en Extended Frege.

## Un problema preciso de contraejemplos

Sea V(x,w) un verificador booleano y C(x) un circuito que propone un testigo. Definir

`Bad_C(x,w) = V(x,w) ∧ ¬V(x,C(x))`.

Un par que satisface Bad_C demuestra que C falla como buscador de testigos para alguna entrada. No hace falta decidir la insatisfacibilidad de V(x,·) para verificar ese par.

Si V y C se dan como circuitos, Bad_C se construye con dos copias de V y una de C. Bajo P=NP, búsqueda SAT encuentra en tiempo polinómico un par si existe, o determina que no existe. Se puede recuperar el par fijando sus bits mediante consultas de decisión.

**Recíproco para el problema general.** Si un algoritmo polinómico encuentra siempre un par cuando Bad_C es satisfacible, para cualquier V y C suministrados como entrada, entonces P=NP. Dada una fórmula φ(w), construir V(x,(b,w)) = b ∧ φ(w) y C(x) = (0,0,…,0). Un par malo existe exactamente cuando φ es satisfacible. Verificar la salida del algoritmo decide SAT. La construcción tiene tamaño polinómico.

La restricción del verificador importa. El recíproco anterior permite variar V con φ. No demuestra que un refutador eficiente para una familia fija y cuidadosamente delimitada de circuitos de SAT implique P=NP.

## Por qué memorizar fallos puede ser insuficiente

Considérese V(x,w) = [w=x] con n bits y un buscador inicial que devuelve cero. Un algoritmo que corrige únicamente cada entrada recibida, guardando la tabla de excepciones y conservando cero como salida por defecto, necesita 2^n−1 correcciones. Para cada x distinto de cero, la entrada sigue fallando hasta que se memoriza explícitamente. El circuito identidad resuelve todos los casos mediante cables.

Esta limitación afecta al método de memorización descrito. Un aprendiz capaz de generalizar puede descubrir la identidad. Tampoco se deduce que el mismo ejemplo sea difícil para SAT.

## Comprobación

```bash
python -B research/refuter_memorization_check.py
```

El script reproduce el número de correcciones para n de 1 a 8. La fórmula 2^n−1 se demuestra por el invariante de la tabla, con independencia del experimento.

## Pregunta para continuar

Precisar una familia fija de verificadores y circuitos, un procedimiento de refutación y una manera de formalizar su corrección en la teoría de pruebas elegida. Registrar por separado el costo de encontrar el contraejemplo y el costo de demostrar la corrección del procedimiento. La hipótesis de una prueba corta es esencial al aplicar los resultados de Pich y Santhanam.

Fuente: J. Pich y R. Santhanam, [Towards P ≠ NP from Extended Frege lower bounds](https://arxiv.org/html/2312.08163), introducción y sección 1.1. La formulación Bad_C es una simplificación para aislar la búsqueda de testigos, no una reproducción del teorema completo.
