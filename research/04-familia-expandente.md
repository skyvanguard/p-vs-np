# Investigación 04 — Familia de Tseitin con expansión demostrable

## Resultado

[TEOREMA] Existen multigrafos bipartitos conectados de grado 8, con 2m vértices y 8m aristas, cuyo corte mínimo entre conjuntos de tamaño entre 2m/3 y 4m/3 es mayor que m/1000, para todo m suficientemente grande.

Se permiten aristas paralelas, cada una con su propia variable. La construcción es probabilística y no proporciona un algoritmo determinista eficiente para encontrar la familia. El argumento extiende el lema de corte de la investigación 01 a multigrafos sin lazos.

## Demostración por el método probabilístico

Tomar dos partes de m vértices cada una. Elegir ocho permutaciones uniformes e independientes de m elementos. Cada permutación define un emparejamiento perfecto. Su unión como multigrafo es 8-regular.

**Cortes.** Por simetría entre un conjunto y su complemento basta considerar U con 2m/3 ≤ |U| ≤ m. Sean A y B sus partes izquierda y derecha, de tamaños a y b. Para un emparejamiento, si Z pares unen A con B, el número de aristas del corte es a+b−2Z. Si el corte total tiene a lo sumo m/1000 aristas, cada emparejamiento tiene a lo sumo esa cantidad. Entonces |a−b| ≤ m/1000, a ≥ (2/3−1/1000)m/2 y b ≤ (1+1/1000)m/2.

Poner p=1/1000 y ℓ=floor(pm). En un emparejamiento con ese corte, al menos a−ℓ elementos de A van a B. Por unión sobre las formas de excluir ℓ elementos, la probabilidad es a lo sumo binom(a,ℓ)(b/m)^(a−ℓ). La cota usa que la probabilidad de enviar un subconjunto fijo de tamaño r a B es (b)_r/(m)_r ≤ (b/m)^r, y vale cero si r>b.

Con H la entropía binaria, binom(a,ℓ) ≤ binom(m,ℓ) ≤ 2^{H(p)m}. Por tanto la probabilidad para un emparejamiento es a lo sumo

`2^{m[H(p) + ((2/3−p)/2−p) log₂((1+p)/2)]} < 2^{−0.319m}`.

El exponente entre corchetes es aproximadamente −0.319947. La independencia da una cota de 2^{−8·0.319m} para que un U fijo tenga un corte tan pequeño. Hay a lo sumo 2^{2m} conjuntos U, así que la probabilidad de algún corte malo es menor que 2^{−0.552m}.

**Conectividad.** Si el multigrafo es disconexo, existe una componente con como máximo m vértices. Por regularidad bipartita tiene k vértices en cada parte, 1 ≤ k ≤ floor(m/2). Para partes fijas de tamaño k, cada permutación debe enviar una a la otra, con probabilidad binom(m,k)^{−8}. La unión sobre las partes y k da

`Σ_{k=1}^{floor(m/2)} binom(m,k)^{−6} ≤ (m/2)m^{−6}`.

Las dos probabilidades de fallo tienden a cero. Existe una realización conectada con la expansión indicada.

## Consecuencia y alcance

Asignar cargas de paridad total impar y codificar cada ecuación de vértice como CNF de anchura 8. Las ocho aristas incidentes son distintas aunque algunas sean paralelas. En el argumento de la investigación 01, invertir una arista del corte sigue cambiando exactamente una ecuación dentro de U. Así, toda refutación por resolución tiene anchura Ω(m).

Hay 8m variables y anchura inicial 8. Por la relación tamaño–anchura de Ben-Sasson y Wigderson, las refutaciones requieren tamaño exp(Ω(m)). La familia admite decisión en tiempo polinómico por eliminación sobre F₂. La cota es específica de resolución y no decide P vs NP.

## Próxima comprobación

Formalizar primero el lema de corte de la investigación 01 para multigrafos con aristas identificadas. Después elegir entre formalizar el argumento probabilístico o sustituirlo por una familia explícita con expansión certificada. La existencia probabilística por sí sola no da un generador determinista eficiente.

Fuentes de contexto: [Ben-Sasson y Wigderson, sección 4.1](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf) y [CSLib Frontier, SizeWidth](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Resolution/SizeWidth.html). La demostración anterior es una derivación elemental del método probabilístico, sin afirmación de novedad.
