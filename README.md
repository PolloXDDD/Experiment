# Separación de clases en Lean 4

**Pregunta abierta.** ¿Se puede demostrar que P ≠ NP sin identificar de antemano un lenguaje que las separe? El proyecto estudia el paso lógico entre testigos que varían con cada cota y un mismo testigo para todas. No contiene una demostración de P ≠ NP.

## El argumento en cinco líneas

En [Principio.lean](Principio.lean), `A i x` y `B j x` dicen que el objeto `x` pertenece a un nivel de cada familia. Los objetos, los índices y las funciones que comparan niveles tienen tipos arbitrarios. Escribimos `total A x` cuando algún nivel de A contiene a x.

1. Supongamos que todo objeto de B pertenece a algún nivel de A.
2. La hipótesis `Uniformiza` permite elegir una sola regla `k` que lleva cada nivel `j` de B a un nivel `f k j` de A, para todos sus objetos.
3. La hipótesis `Desborde` ofrece, para esta regla, un nivel `j` y un objeto de B que queda fuera de `A (f k j)`.
4. Las dos afirmaciones se contradicen.
5. Por lógica clásica, existe un objeto de B que escapa a todos los niveles de A.

El teorema `salto` formaliza el argumento. El teorema `criterio` prueba que, bajo inclusión y uniformización, el desborde equivale a la desigualdad de las clases. La equivalencia identifica la obligación pendiente.

[Generalidad.lean](Generalidad.lean) contiene los ejemplos introductorios de cuantificación y la prueba de que una inclusión puede ser una igualdad.

## Verificación

Con Lean 4.19.0, sin Mathlib, se pueden comprobar los dos archivos independientemente.

```sh
lean -DwarningAsError=true Generalidad.lean
lean -DwarningAsError=true Principio.lean
```
