# Guía en castellano del problema #601

Para leer sin formación en teoría de conjuntos. Las pruebas están en el artículo.

## El resultado en pocas frases

Erdős, Hajnal y Milner preguntaron si cierta propiedad de los grafos infinitos se cumple siempre. Las reglas habituales de las matemáticas (los axiomas ZFC) no bastan para decir «sí, siempre». Tampoco pueden
descartar ese «sí», salvo que sea contradictoria una hipótesis conocida sobre infinitos muy grandes. El trabajo demuestra además que el «sí» y esa hipótesis son exactamente igual de fuertes.
La pregunta más general, para qué ordinales se cumple la propiedad, no queda resuelta: aquí solo se da un criterio bajo una hipótesis adicional.

## La pregunta

**Grafo.** Puntos y líneas que unen algunos pares de puntos.

**Camino infinito.** Una sucesión de puntos distintos, sin final, en la que cada uno está unido al siguiente.

**Conjunto independiente.** Un grupo de puntos sin ninguna línea entre ellos.

**Ordinales.** Son las formas posibles de una lista ordenada que puede seguir después del infinito. Primero 0, 1, 2, 3… Después de todos ellos viene ω, luego ω+1, y así sucesivamente. Un ordinal *límite* es una lista sin último elemento.

La pregunta es esta. Si los puntos del grafo forman una lista con la forma del ordinal límite α, ¿hay siempre un camino infinito o un grupo sin líneas *tan largo como la lista entera*, es decir, con la misma forma α?

Un ejemplo. Si α es ω (0, 1, 2, 3…), la respuesta es sí. O bien se puede ir saltando de vecino en vecino sin parar y sin repetir ningún punto, o bien hay infinitos puntos sin ninguna línea entre ellos.

## Qué se sabía

* Para los α menores que un ordinal concreto, llamado ω₁^{ω+2}, la respuesta es sí (Erdős, Hajnal y Milner, 1970).
* Para ese mismo ordinal la respuesta depende de los axiomas que se añadan. Es «no» si se acepta la hipótesis del continuo, y «sí» con otro axioma conocido (Larson, Baumgartner, Atharva).

Quedaba por saber si la respuesta puede ser «sí» *para todos los ordinales a la vez*, como conjeturaron Erdős, Hajnal y Milner.

## Qué se demuestra

Un cardinal ω-Erdős es un infinito tan grande que, se coloreen como se coloreen con dos colores sus grupos finitos de elementos, queda una parte infinita ordenada en la que el color depende solo del tamaño del grupo. ZFC no puede demostrar que exista, y los especialistas lo consideran una hipótesis
razonable.

El teorema principal dice que estas dos afirmaciones son equivalentes:

1. No hay contradicción en suponer que la respuesta es «sí» para todos los ordinales límite.
2. No hay contradicción en suponer que existe un cardinal ω-Erdős.

De 2 a 1 se parte de un universo con ese cardinal y se le añaden muchos números reales nuevos con la técnica llamada *forcing*. En el universo ampliado la respuesta es siempre «sí».
De 1 a 2 se parte de un universo en el que la respuesta es siempre «sí» y se mira su parte más austera, el universo constructible de Gödel. Allí aparece el cardinal.

La pieza que une los dos lados es una propiedad que estudió Shelah, la de las *sucesiones libres*. Unos infinitos la tienen y otros no. Un infinito la tiene si, aunque cada grupo finito de sus elementos prohíba una lista de otros elementos (como mucho tan larga como 0, 1, 2, 3…), siempre se puede encontrar una sucesión infinita creciente en la que ningún término está prohibido por los que vienen después.

## Qué queda contestado y qué no

Hay que separar tres cosas.

**1. La pregunta del problema: ¿para qué ordinales es «sí»?** Este trabajo solo da un criterio para todos los ordinales si se acepta una hipótesis más, la hipótesis generalizada del continuo. Sin ella, la pregunta general sigue abierta aquí. Por eso lo prudente es presentarlo como un *resultado parcial* sobre la pregunta general, y no como la solución del problema.

**2. La versión «sí, para todos».** Esta parte se cierra sin hipótesis añadidas, pero la conclusión no es un «sí» ni un «no». Los axiomas habituales no bastan para demostrar el «sí, para todos», cosa que ya se sabía. Lo que, hasta donde sabemos, no se había demostrado antes es que tampoco permiten descartarlo, salvo que sea contradictoria la hipótesis de los cardinales ω-Erdős, y que esa hipótesis es la medida exacta de lo que cuesta el «sí».

**3. El criterio para cada ordinal.** Si se acepta la hipótesis generalizada del continuo, el artículo dice exactamente cuándo la respuesta es «sí» y cuándo es «no». En los casos pequeños el criterio se calcula del todo. En otros se expresa con una propiedad de los cardinales que puede depender a su vez de los axiomas.
Una parte del criterio, la de los ordinales con un exponente de tamaño «singular», es un resultado previo de Atharva; el artículo incluye una demostración más corta, válida bajo esa misma hipótesis. Atharva dio también, en diciembre de 2026, dos criterios distintos que valen para todos los ordinales límite sin esa hipótesis. Otras dos personas publicaron ese mes sendas equivalencias, también sin ella; el artículo las cita.

## Qué ha comprobado el ordenador

Lean es un programa que revisa demostraciones paso a paso. Con Lean se ha comprobado:

* el teorema principal, formulado como afirmación sobre demostraciones formales a partir de ZFC,
* que ZFC no puede demostrar el «sí» para todos los ordinales, y que no puede refutarlo si y solo si la hipótesis de los cardinales ω-Erdős no es contradictoria,
* los teoremas sobre grafos y ordinales en los que se apoya, y el criterio para todos los ordinales límite bajo la hipótesis generalizada del continuo.

Está solo en el artículo, sin pasar a Lean:

* que basta añadir tantos números reales como indica el cardinal (la prueba en Lean añade una cantidad infinita mayor, lo que no cambia el teorema principal),
* que ZFC junto con el «sí» demuestra que ZFC no es contradictorio, de modo que la hipótesis adicional no se puede evitar,
* una segunda demostración, alternativa, de una de las mitades,
* que la versión del universo de Gödel que usa Lean es la habitual (el teorema principal no depende de esto),
* un resultado final sobre otro tipo de cardinales grandes, los medibles.

El archivo `CLAIMS.md` lo detalla.

La comprobación se hizo en un solo ordenador y en dos fases: primero se compilaron desde cero los 166 módulos del proyecto (la biblioteca general Mathlib se descargó ya compilada de su fuente oficial) y después, sobre ese mismo resultado, se pasaron los demás controles. Los archivos de Lean eran idénticos en las dos. Terminó sin errores. Antes de publicar no se había hecho de una sola vez ni en otra máquina. Las repeticiones en los servidores de GitHub aparecen en la [página de ejecuciones](https://github.com/jrusakie/erdos-601/actions/workflows/lean.yml).

## Quién lo ha hecho

Las demostraciones, el código y los textos los escribieron sistemas de inteligencia artificial dirigidos por Juan Rusakiewicz Serna: primero Codex, de OpenAI, con el modelo GPT-6.3 Astra, y después Claude Opus 5.6, de Anthropic. Juan no ha verificado las demostraciones por su cuenta. Lean garantiza que las pruebas formales son correctas; que los enunciados formales digan lo que se pretende tiene que juzgarlo una persona que los lea.

## Qué falta

* Que lo lea una persona experta. Hasta ahora lo han revisado solo sistemas de IA.
* Un dictamen externo. No había ninguno al publicar esta versión.
