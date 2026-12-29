# Nonconstructive class separation in Lean 4

**P versus NP remains open.** This project proves an abstract principle in two lines of Lean, specializes it to clocked Turing machines, and gives exact bounds for tests with fixed inputs. The missing step is to prove that one description bound works against arbitrarily many opponents.

## The abstract argument

[ChoicePrinciple.lean](ChoicePrinciple.lean) stands on its own. It uses arbitrary types and an arbitrary relation.

```lean
universe u v

theorem against_every_rule {X : Type u} {Y : Type v} (R : X → Y → Prop) :
    (∀ f : X → Y, ∃ x, R x (f x)) ↔ ∃ x, ∀ y, R x y := by
  simpa only [not_exists, Classical.not_forall, Classical.not_not] using
    (not_congr (Classical.skolem (p := fun x y => ¬ R x y))).symm
```

If every candidate failed somewhere, classical choice could assign one defeating challenge to each candidate. If **every** such assignment fails, some candidate succeeds against all challenges. The proof never has to identify it.

## The open step

Let $T(b,n,m)$ mean that one of the first $b$ nondeterministic descriptions disagrees with each of the first $n$ deterministic descriptions on at least one of the first $m$ input words. Different opponents may have different distinguishing words. Each fixed triple is decidable.

| Quantifiers | Result in the clocked model |
| --- | --- |
| $\forall n\;\exists b,m\;T(b,n,m)$ | [Proved](Diagonal.lean). The candidate bound may grow. |
| $\exists b\;\forall n\;\exists m\;T(b,n,m)$ | [Equivalent to P ≠ NP](Arithmetic.lean). Open. |
| $\exists b,m\;\forall n\;T(b,n,m)$ | [Refuted](Arithmetic.lean). Fixed inputs allow lookup tables. |

Substituting $R(b,n) = \exists m\;T(b,n,m)$ into the abstract argument gives the following [equivalent target](Challenges.lean).

$$
\forall f : \mathbb N \to \mathbb N,\quad \exists b,m\;T(b,f(b),m).
$$

The bound may now depend on the entire function $f$. This includes noncomputable functions. [Enumeration.lean](Enumeration.lean) explains why testing a prescribed countable list of functions can mislead.

## A sharp threshold

Choose a pool of candidates first. Opponents can be **any** list of at most $n$ deterministic machines, with unrestricted descriptions and polynomial clocks. A candidate wins if it disagrees with every opponent on at least one selected word.

* **Words chosen after the opponents.** For every positive $n$, a winning pool of at most $n$ candidates exists if and only if P ≠ NP. With $n+1$ candidates, [deterministic machines suffice](Threshold.lean). For $n \ge 2$, [exactly two words suffice](Adaptive.lean) with that extra candidate.
* **Words chosen before the opponents.** With at most $b$ candidates and $r$ words, [success is possible exactly when](FixedInputs.lean) $n < b$ and $n < 2^r$.

For example, consider two words. Four opponents can cover all four answer patterns `00`, `01`, `10`, `11` if the words are fixed beforehand. When the words are chosen last, five candidates can always beat four opponents. Even the case with two candidates, two opponents and two adaptive words is already [equivalent to P ≠ NP](Checks.lean).

## Verification

```sh
lake build
```

The project pins Lean 4.19.0 and uses no external packages. The build checks [50 examples](Checks.lean), treats warnings as errors, and [audits proof dependencies](Audit.lean) against Lean's standard axioms. Run `lean ChoicePrinciple.lean` to check the shortest argument alone.

[Proof notes](ProofNotes.md) cover the machine conventions, state bounds, the constant-clock separation, and the limits of diagonalization. The classes use [clocked, single-tape machines](Machines.lean). Lean [verifies their acceptance semantics](Semantics.lean). Simulations between different machine conventions are outside this formalization.
