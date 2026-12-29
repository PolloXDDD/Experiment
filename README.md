# Class separation in Lean 4

Can a proof establish that one language escapes every polynomial bound without identifying the language in advance?

**Status.** Lean verifies a general separation principle, a reduction to a fixed level and a counterexample to a tempting shortcut. The required lower bound for P versus NP is open.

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

## Why matching levels can mislead

Suppose the grade-k level for a is strictly smaller than the grade-k level for b at **every** k. An object that escapes at grade k might enter the first cone at grade k + 1. [FiniteEvidence.lean](FiniteEvidence.lean) proves this can happen even with monotone levels, identities and composition.

The example uses pairs of natural numbers. A grade-k comparison allows the first coordinate of the source to exceed the target's by at most k. The second coordinate may increase only if k exceeds a chosen cutoff and a proposition p holds. The two targets are (0, 0) and (1, 1).

| What is observable? | p is true | p is false |
| --- | --- | --- |
| Every comparison through the cutoff | Identical | Identical |
| Inclusion at each matching grade | Strict | Strict |
| The two unions | Equal | Different |

For example, (k + 1, 0) witnesses strict inclusion at grade k in both systems. The theorem `equality_iff` proves equality of the unions exactly when p holds. The theorem `no_cutoff` fixes one separated system and produces a matching equal system for every cutoff.

This rules out a general inference from bounded observations of the reduction relation. It leaves open proofs that use further structure or reason about all grades at once.

## A finite pool with growing tests

[FiniteTests.lean](FiniteTests.lean) handles two enumerations A and B of functions on the natural numbers. A finite test asks whether one of the first b candidates in B can disagree with every one of the first n functions in A. Each disagreement must occur among the first m observations. Different opponents can have different witnesses.

The theorem `bounded_iff` proves the following for every fixed b.

$$
\forall n\;\exists m\;\mathrm{Window}(A,B,b,n,m)
\quad\Longleftrightarrow\quad
\exists j<b\;\forall i\; A_i\ne B_j.
$$

The candidate can change at each stage. If every candidate had a matching function in A, finitely many matches would fit inside some common prefix of A. That prefix defeats the entire pool.

Two checks explain the order of the quantifiers.

* `growing_pool` uses the same enumeration on both sides. The singleton at n escapes the previous n singletons, so letting b grow with n gives a misleading success at every stage.
* `no_fixed_window` shows that if A realizes every finite pattern, any fixed observation bound m eventually fails. Polynomial-time languages can realize finite patterns by lookup.

## Verification

Run `lake build` with Lean 4.19.0. The project has no external dependencies and treats warnings as errors. The central proof also runs on its own with `lean Principle.lean`.

[Generality.lean](Generality.lean) contains the introductory examples of quantification and the proof that inclusion alone allows equality.
