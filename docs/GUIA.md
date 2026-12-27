# Guía en castellano del problema #601

Para leer sin formación en teoría de conjuntos. Las pruebas están en el artículo.

## El resultado en pocas frases

Erdős, Hajnal y Milner preguntaron para qué ordinales se cumple cierta propiedad de los grafos infinitos, y conjeturaron que se cumple siempre. Aquí se da una condición exacta para cada ordinal, demostrada con las reglas habituales
de las matemáticas (los axiomas ZFC) y sin ninguna hipótesis más. La condición no habla de grafos: habla de listas finitas y de adivinar el término siguiente. Es una variante más corta de criterios que Atharva publicó en diciembre de 2026.

La condición no es una lista cerrada de ordinales, y no puede haber una que valga siempre, porque para algunos ordinales la respuesta depende de qué axiomas se añadan a ZFC. Por eso se estudia también la conjetura «se cumple siempre»: ZFC no puede demostrarla, y
tampoco puede descartarla, salvo que sea contradictoria una hipótesis conocida sobre infinitos muy grandes.

## La pregunta

**Grafo.** Puntos y líneas que unen algunos pares de puntos.

**Camino infinito.** Una sucesión de puntos distintos, sin final, en la que cada uno está unido al siguiente.

**Conjunto independiente.** Un grupo de puntos sin ninguna línea entre ellos.

**Ordinales.** Son las formas posibles de una lista ordenada que puede seguir después del infinito. Primero 0, 1, 2, 3… Después de todos ellos viene ω, luego ω+1, y así sucesivamente. Un ordinal *límite* es una lista sin último elemento.

La pregunta es esta. Si los puntos del grafo forman una lista con la forma del ordinal límite α, ¿hay siempre un camino infinito o un grupo sin líneas *tan largo como la lista entera*, es decir, con la misma forma α?

Un ejemplo. Si α es ω (0, 1, 2, 3…), la respuesta es sí. O bien se puede ir saltando de vecino en vecino sin parar y sin repetir ningún punto, o bien hay infinitos puntos sin ninguna línea entre ellos.

## La respuesta

**Ordinales previsibles.** Imagina una colección de palabras finitas, una por cada puesto de una lista con la forma del ordinal b. Las letras se toman de un alfabeto tan grande como b. Un *adivino* es una regla fija que, a la vista del comienzo de una palabra, apuesta por la letra siguiente.
El ordinal b es *previsible* si se puede escribir la colección de modo que

1. no se pueda seguir ninguna palabra sin fin cuyos comienzos sean todos comienzos de palabras de la colección, y
2. ante cualquier adivino, las palabras en las que no acierta *ninguna* letra ocupen solo una parte pequeña de la lista, de forma menor que b.

**El criterio.** Todo ordinal se descompone de una sola manera en sumandos sencillos, que son potencias de ω, igual que un número se descompone en unidades, decenas y centenas. La respuesta para α es «sí» exactamente cuando ninguno de esos sumandos es previsible.

**Por qué es útil.** Convierte una pregunta sobre todos los grafos en una pregunta sobre listas finitas, y permite calcular muchos casos:

* Si el ordinal es numerable, o si su exponente tiene tamaño «singular», la respuesta es «sí».
* Entre los ordinales de tamaño ω₁ como mucho solo hay dos posibilidades. O la respuesta es «sí» para todos, o es «sí» exactamente hasta un ordinal concreto llamado ω₁^{ω+2} y «no» a partir de él. Cuál de las dos ocurre depende de los axiomas que se añadan.
* Con la hipótesis generalizada del continuo hay una condición exacta para todos los ordinales, expresada con rangos de funciones.

## Qué se sabía

* Para los α menores que ω₁^{ω+2} la respuesta es «sí» (Erdős, Hajnal y Milner, 1970).
* Para ese mismo ordinal la respuesta depende de los axiomas que se añadan. Es «no» si se acepta la hipótesis del continuo, y «sí» con otros axiomas conocidos (Larson, Baumgartner, Atharva).
* Atharva publicó en diciembre de 2026 dos criterios que valen para todos los ordinales límite sin hipótesis añadidas, el caso «singular» y la alternativa para los ordinales de tamaño ω₁. Otras dos personas publicaron ese mes sendas equivalencias.

Lo que se añade aquí al criterio es una simplificación: una sola condición, con una definición corta, y demostraciones más breves. No es un descubrimiento independiente del suyo.

## La conjetura «sí, para todos»

Un cardinal ω-Erdős es un infinito tan grande que, se coloreen como se coloreen con dos colores sus grupos finitos de elementos, queda una parte infinita ordenada en la que el color depende solo del tamaño del grupo. ZFC no puede demostrar que exista, y los especialistas lo consideran una hipótesis
razonable.

El artículo demuestra que estas dos afirmaciones son equivalentes:

1. No hay contradicción en suponer que la respuesta es «sí» para todos los ordinales límite.
2. No hay contradicción en suponer que existe un cardinal ω-Erdős.

De 2 a 1 se parte de un universo con ese cardinal y se le añaden muchos números reales nuevos con la técnica llamada *forcing*. En el universo ampliado la respuesta es siempre «sí».
De 1 a 2 se parte de un universo en el que la respuesta es siempre «sí» y se mira su parte más austera, el universo constructible de Gödel. Allí aparece el cardinal.

Que ZFC no puede demostrar el «sí, para todos» ya se sabía. Lo que no hemos encontrado antes en la bibliografía es la medida exacta de lo que cuesta.

## Qué queda contestado y qué no

* **¿Para qué ordinales es «sí»?** Contestado con una condición exacta, válida en ZFC. Si una condición de este tipo es la respuesta que Erdős buscaba es una cuestión de criterio, no de matemáticas. No es una lista, y para un ordinal concreto comprobar la condición puede ser difícil o depender de los axiomas.
* **¿Es «sí» para todos?** ZFC no lo decide, y se sabe exactamente cuánto cuesta suponerlo. Esto no demuestra la conjetura ni la refuta.

## Qué ha comprobado el ordenador

Lean es un programa que revisa demostraciones paso a paso. Con Lean se ha comprobado:

* el criterio, con el enunciado oficial del problema en la colección Formal Conjectures y la respuesta escrita en el hueco que allí se deja,
* la alternativa para los ordinales de tamaño ω₁ y el criterio bajo la hipótesis generalizada del continuo,
* la equivalencia con los cardinales ω-Erdős, formulada como afirmación sobre demostraciones formales a partir de ZFC,
* que ZFC no puede demostrar el «sí» para todos los ordinales, y que no puede refutarlo si y solo si la hipótesis de los cardinales ω-Erdős no es contradictoria.

Está solo en el artículo, sin pasar a Lean:

* que basta añadir tantos números reales como indica el cardinal (la prueba en Lean añade una cantidad infinita mayor, lo que no cambia el resultado),
* que ZFC junto con el «sí» demuestra que ZFC no es contradictorio, de modo que la hipótesis adicional no se puede evitar,
* un teorema conocido de Bartoszyński que permite expresar de forma habitual una de las hipótesis sobre los ordinales de tamaño ω₁,
* una segunda demostración, alternativa, de una de las mitades de la equivalencia,
* que la versión del universo de Gödel que usa Lean es la habitual (la equivalencia no depende de esto),
* un resultado final sobre otro tipo de cardinales grandes, los medibles.

El archivo `CLAIMS.md` lo detalla.

La comprobación se hizo en un solo ordenador, de una sola vez y desde una copia limpia: se compilaron desde cero los 180 módulos del proyecto (la biblioteca general Mathlib se descargó ya compilada de su fuente oficial) y se pasaron todos los controles. Terminó sin errores. Antes de publicar no se había hecho en otra máquina. Las repeticiones en los servidores de GitHub aparecen en la [página de ejecuciones](https://github.com/jrusakie/erdos-601/actions/workflows/lean.yml).

## Quién lo ha hecho

Las demostraciones, el código y los textos los escribieron sistemas de inteligencia artificial dirigidos por Juan Rusakiewicz Serna: primero Codex, de OpenAI, con el modelo GPT-6.3 Astra, y después Claude Opus 5.6, de Anthropic. Juan no ha verificado las demostraciones por su cuenta. Lean garantiza que las pruebas formales son correctas; que los enunciados formales digan lo que se pretende tiene que juzgarlo una persona que los lea.

## Qué falta

* Que lo lea una persona experta. Hasta ahora lo han revisado solo sistemas de IA.
* Un dictamen externo. No había ninguno al publicar esta versión.
