# Class separation in Lean 4

**Open question.** Can we prove P ≠ NP without first identifying a language that separates them? This experiment studies how to pass from a different witness for each bound to one witness that escapes every bound. P versus NP remains open.

## The five-line proof

In [Principle.lean](Principle.lean), `A i x` and `B j x` express membership in two families of levels. The objects, indices and comparison rules can have arbitrary types. We write `total A x` when some level of A contains x.

1. Suppose every object in B belongs to some level of A.
2. By `Uniformity`, one rule k sends each level j of B into level f(k, j) of A.
3. By `Gaps`, that particular rule fails on some object x at some level j.
4. Steps 2 and 3 contradict each other.
5. Classical logic gives a single object of B outside every level of A.

The theorem `separate` proves this implication. Under inclusion and uniformity, `separation_iff_gaps` shows that the gaps are equivalent to the separation. Proving them for the intended classes remains the central problem.

[Generality.lean](Generality.lean) gives introductory examples of quantification and explains why inclusion alone allows equality.

## Verification

Both files run independently with Lean 4.19.0 and its standard distribution. No Mathlib installation is required.

```sh
lean -DwarningAsError=true Generality.lean
lean -DwarningAsError=true Principle.lean
```
