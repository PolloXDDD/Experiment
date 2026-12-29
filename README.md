# Class separation in Lean 4

Can a proof establish that one language escapes every polynomial bound without identifying the language in advance?

**Status.** Lean verifies a general separation principle and a reduction to a fixed level. The required lower bound for P versus NP is open.

## The five-line proof

In [Principle.lean](Principle.lean), `A i x` and `B j x` express membership in two families of levels. The objects and indices have arbitrary types. Write `total A x` when some level of A contains x.

* **Uniformity.** If every B object belongs to some A level, one rule k sends each B level j into A level f(k, j).
* **Gaps.** For every rule k, some object in some B level j lies outside A level f(k, j). Both the object and the level may depend on k.

Assume no B object escapes all A levels. Classical logic puts every B object in some A level. Uniformity now supplies one rule for all of them. The gap for that very rule is a contradiction.

The theorem `separate` proves this implication. Under inclusion and uniformity, `separation_iff_gaps` identifies exactly what is left to prove.

## One fixed level suffices

[Reductions.lean](Reductions.lean) writes `R(k, x, y)` for a reduction from x to y of grade k. The cone of y contains every x that reduces to y at some grade. Identity and composition imply uniformity. If a reduces to b, the theorem `fixed_level` gives

$$
\mathrm{cone}(a) \ne \mathrm{cone}(b)
\quad\Longleftrightarrow\quad
\forall k\;\exists x\;[R(e,x,b) \land \neg R(k,x,a)].
$$

The grade e of the identity stays fixed. To see the reverse implication, assume the cones coincide. Then b reduces to a at some grade k. Composing with that reduction takes every grade-e reduction to b into a grade-k reduction to a, contradicting the witness for k.

### How this applies to P versus NP

The following interpretation uses standard complexity theory. The Lean files verify the abstract theorems. They do not formalize Turing machines or the completeness theorem.

* Let objects be binary languages and let grade k mean a deterministic many-one reduction in time $O((n+1)^{k+1})$ on a multitape machine.
* A linear-time identity has grade 0. A grade-j reduction followed by a grade-k reduction has grade $(j+1)(k+1)-1$, since output length is bounded by running time.
* Take a to be the singleton language containing the string `1`. Its cone is P. A decider can output `1` or `0`, and a reduction to a gives a decider by checking the output.
* Take b to be any NP-complete language under polynomial-time many-one reductions. Its cone is NP by completeness and closure under these reductions.

The open step is to establish, for every k, the existence of a language that reduces to b in linear time and has no deterministic decision procedure within grade k. Allowing a different language for each k is valid. The equivalence alone gives no such lower bound.

## Verification

Run `lake build` with Lean 4.19.0. The project has no external dependencies and treats warnings as errors. The central proof also runs on its own with `lean Principle.lean`.

[Generality.lean](Generality.lean) contains the introductory examples of quantification and the proof that inclusion alone allows equality.
