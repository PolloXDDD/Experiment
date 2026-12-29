# Proof notes

[Generality.lean](Generality.lean) starts with the distinction between an arbitrary matrix and the existence of some matrix. The separation arguments below work with arbitrary objects before specializing to machines.

## What one number would have to do

The numerical criterion is in [Arithmetic.lean](Arithmetic.lean). Each test $T(b,n,m)$ asks whether **one** of the first b candidate descriptions disagrees with **each** of the first n deterministic descriptions on at least one of the first m input words. The input may vary with the opponent. For any fixed triple, the test is decidable.

| Statement | Status in the clocked model |
| --- | --- |
| $\forall n\;\exists b,m\; T(b,n,m)$ | Proved in `finite_stage`. |
| $\exists b\;\forall n\;\exists m\; T(b,n,m)$ | Equivalent to P ≠ NP by `Clocked.Arithmetic.separation_iff`. Open. |
| $\exists b,m\;\forall n\; T(b,n,m)$ | Refuted by `no_fixed_inputs`. |

The challenge is to fix b once and for all while allowing m to depend on n. No particular machine has to be identified.

[Encoding.lean](Encoding.lean) gives a binary description for every clocked machine and proves that decoding recovers it. A description that yields a nondeterministic table on the deterministic side is mapped to a rejecting machine. Every deterministic machine has a genuine description. The input numbering is a bijection, with shorter words first. Theorem `bits_iff` expresses the bound directly in bits.

## The choice principle

[ChoicePrinciple.lean](ChoicePrinciple.lean) proves the following using classical choice.

```lean
universe u v

theorem against_every_rule {X : Type u} {Y : Type v} (R : X → Y → Prop) :
    (∀ f : X → Y, ∃ x, R x (f x)) ↔ ∃ x, ∀ y, R x y := by
  simpa only [not_exists, Classical.not_forall, Classical.not_not] using
    (not_congr (Classical.skolem (p := fun x y => ¬ R x y))).symm
```

If each candidate x failed somewhere, choice could assign one defeating challenge f(x) to every candidate. Defeating **every** such assignment therefore gives a universally successful candidate.

Substitute $R(b,n) = \exists m\;T(b,n,m)$. The theorem `rules_iff` in [Challenges.lean](Challenges.lean) makes the remaining claim equivalent to

$$
\forall f : \mathbb N \to \mathbb N,\quad \exists b,m\; T(b,f(b),m).
$$

Now the budget b may depend on the whole function f. The quantifier covers arbitrary functions, including noncomputable ones. Bounded functions pass unconditionally. No countable list can dominate every function pointwise.

**Why a list of successful schedules can mislead.** [Enumeration.lean](Enumeration.lean) starts from any countable list of proposed schedules. It constructs two enumerations of exactly the same languages, the empty language and all singletons. One enumeration delays each singleton long enough that every listed schedule eventually passes. The theorems `same_languages`, `scheduled_success` and `no_uniform_bound` verify all three claims. These enumerations depend on the list. The result concerns general reasoning about enumerations and leaves the fixed machine encoding open.

[Diagonal.lean](Diagonal.lean) gives an explicit deterministic witness for each finite stage. A related diagonal construction defeats all machines with descriptions of length at most d. Its pointwise limit falls outside NP itself, so this sequence does not yield the language we need.

## The finite-pool theorem

[Machines.lean](Machines.lean) defines P and NP as classes of Boolean languages and proves `Clocked.separation_iff`.

```lean
theorem separation_iff :
    P ≠ NP ↔ ∃ pool : List Machine, ∀ tests : List Deterministic,
      ∃ inputs : List Word, Passes pool tests inputs :=
  FinitePool.separation_iff evalD eval inclusion
```

Choose one **fixed finite pool** of nondeterministic machines. An opponent supplies any finite list of deterministic machines. A passing test gives a finite list of words and one pool member that disagrees with each opponent on at least one listed word. The member and the words may depend on the opponent list.

Why does this suffice? If every pool member had a deterministic equivalent, one could put one such equivalent per member into a single finite list. No member could pass against that list. A pool that passes every list must therefore contain a survivor, even if the proof never identifies which member it is. The reverse direction uses a singleton pool.

[FinitePool.lean](FinitePool.lean) proves this for arbitrary types of candidates, tests, inputs and outputs. Its central lemma, `compact`, uses no special feature of machines. Every fixed triple of lists in `Clocked.Passes` is decidable. The quantifier over **all** test lists remains unbounded.

### Machine conventions

Each machine has a finite transition table and a clock $(c+1)(n+1)^d$. A configuration uses a two-way infinite tape with symbols zero, one and blank. An accepting branch must reach an accept instruction within its clock. A deterministic machine has at most one action per state and scanned symbol. In this model, `Clocked.inclusion` follows by forgetting that restriction.

The clock measures transitions along one branch. The Lean interpreter can explore many branches. [Semantics.lean](Semantics.lean) defines an accepting branch inductively and proves both directions of the correspondence with the interpreter. It also proves uniqueness of the action offered by a deterministic machine whenever an action is available. The development leaves the standard simulation between machine conventions outside the formal proof.

### The exact role of the pool size

[Threshold.lean](Threshold.lean) bounds the number of opponents, while their programs and clocks may be arbitrarily large. In `Wins n pool`, the pool is chosen first and the distinguishing words may depend on the opponents.

For positive n, `equal_size_iff` states that a winning pool with at most n members exists exactly when P ≠ NP. If all pool members had deterministic equivalents, there would be room for one opponent per member. In the other direction, a single language outside P would suffice.

With one extra member the picture changes. [Patterns.lean](Patterns.lean) chooses r words with $2^r > n$ and builds n + 1 deterministic machines with distinct answer patterns on those words. Any n opponents use at most n patterns. At least one of the chosen machines therefore escapes all of them. The input list is fixed before the opponent list is known.

For positive n, take $r = \lfloor\log_2 n\rfloor + 1$. Every machine in this pool has fewer than $2r$ states and a linear clock. [StateBound.lean](StateBound.lean) proves the table size formula and the earlier direct bound of fewer than $2n$ states. These are state counts. The binary descriptions also encode transitions and clocks.

[FixedInputs.lean](FixedInputs.lean) proves that both resource bounds are sharp for fixed inputs. If there are at most n candidates, use one deterministic lookup table per candidate. If $2^r \le n$, use one per possible answer pattern on the selected words. In either case every candidate is matched.

### Choosing two words after the opponents

[Adaptive.lean](Adaptive.lean) takes one candidate for each coordinate of words of length $n+1$. The $n$ opponents have at most $2^n$ joint answer vectors on the $2^{n+1}$ words of this length. Two distinct words therefore yield identical answers from every opponent. Some coordinate differs. Its candidate disagrees with each opponent on at least one of the two words.

This proof uses $n+1$ deterministic candidates. When $n \ge 2$, the two constant opponents rule out success with only one word. When the pool has at most n members, any win implies P ≠ NP. With one word per opponent allowed, the converse also holds. These statements require no closure assumptions.

[TwoWords.lean](TwoWords.lean) considers the stronger demand for one fixed finite pool that supplies such pairs for **all** finite opponent lists. The theorem `pairs_suffice` proves that this would imply P ≠ NP. The reverse direction in `pairs_iff_of_closed` assumes that a Boolean function of finitely many deterministic machine answers can itself be computed by a deterministic clocked machine. This is an explicit hypothesis. The project does not implement that compilation step.

### A separation the method proves

[Prefix.lean](Prefix.lean) applies the finite-pool theorem to machines with a **constant clock**, including branching machines. In k steps they cannot distinguish k zeros followed by a zero from k zeros followed by a one. A one-state deterministic scanner accepts exactly when it encounters a one. The same scanner beats every constant-clock opponent, with the pair of inputs chosen for that opponent.

The theorem `constant_vs_NP` proves a strict separation for this restriction. The theorem `too_short_iff` locates the limit of the argument. In this clock convention, the probe is out of reach for some k exactly when the clock has degree zero. The scanner itself belongs to P.

### What finite observations can rule out

[Lookup.lean](Lookup.lean) constructs a deterministic transition table for any language L and cutoff d. It answers every word of length at most d exactly as L does and rejects longer words. The machine uses one step per bit and a final step on the blank cell. Its table can grow with d.

This gives three unconditional results inside the machine model.

| Theorem | Consequence |
| --- | --- |
| `no_fixed_inputs` | If the words are fixed before the opponents, one lookup table per candidate defeats the entire pool. |
| `moving_pool` | If the pool is chosen after the opponents, a single deterministic candidate suffices. It inverts opponent i on the word of i ones. |
| `transfer` | If every failure of a property can be certified by finitely many input answers, and every language in P has the property, then every language has it. |

The last statement applies even when the finite certificate depends on the language. Consequently, a property that separates P from NP must use more information than such certificates provide.

## A second route through graded reductions

In [Principle.lean](Principle.lean), `A i x` and `B j x` express membership in two families of levels. The objects and indices have arbitrary types. Write `total A x` when some level of A contains x.

* **Uniformity.** If every B object belongs to some A level, one rule k sends each B level j into A level f(k, j).
* **Gaps.** For every rule k, some object in some B level j lies outside A level f(k, j). Both the object and the level may depend on k.

Assume no B object escapes all A levels. Classical logic puts every B object in some A level. Uniformity now supplies one rule for all of them. The gap for that very rule is a contradiction.

The theorem `separate` proves this implication. Under inclusion and uniformity, `separation_iff_gaps` identifies exactly what is left to prove.

### One fixed level suffices

[Reductions.lean](Reductions.lean) writes `R(k, x, y)` for a reduction from x to y of grade k. The cone of y contains every x that reduces to y at some grade. Identity and composition imply uniformity. If a reduces to b, the theorem `fixed_level` gives

$$
\mathrm{cone}(a) \ne \mathrm{cone}(b)
\quad\Longleftrightarrow\quad
\forall k\;\exists x\;[R(e,x,b) \land \neg R(k,x,a)].
$$

The grade e of the identity stays fixed. To see the reverse implication, assume the cones coincide. Then b reduces to a at some grade k. Composing with that reduction takes every grade-e reduction to b into a grade-k reduction to a, contradicting the witness for k.

### How this applies to P versus NP

This alternative interpretation uses standard complexity theory. Its connection to completeness and the simulation overhead of reductions are explained here informally. The machine theorem above is independent of this interpretation.

* Let objects be binary languages and let grade k mean a deterministic many-one reduction in time $O((n+1)^{k+1})$ on a multitape machine.
* A linear-time identity has grade 0. A grade-j reduction followed by a grade-k reduction has grade $(j+1)(k+1)-1$, since output length is bounded by running time.
* Take a to be the singleton language containing the string `1`. Its cone is P. A decider can output `1` or `0`, and a reduction to a gives a decider by checking the output.
* Take b to be any NP-complete language under polynomial-time many-one reductions. Its cone is NP by completeness and closure under these reductions.

The open step is to establish, for every k, the existence of a language that reduces to b in linear time and has no deterministic decision procedure within grade k. Allowing a different language for each k is valid. The equivalence alone gives no such lower bound.

### Why matching levels can mislead

Suppose the grade-k level for a is strictly smaller than the grade-k level for b at **every** k. An object that escapes at grade k might enter the first cone at grade k + 1. [FiniteEvidence.lean](FiniteEvidence.lean) proves this can happen even with monotone levels, identities and composition.

The example uses pairs of natural numbers. A grade-k comparison allows the first coordinate of the source to exceed the target's by at most k. The second coordinate may increase only if k exceeds a chosen cutoff and a proposition p holds. The two targets are (0, 0) and (1, 1).

| What is observable? | p is true | p is false |
| --- | --- | --- |
| Every comparison through the cutoff | Identical | Identical |
| Inclusion at each matching grade | Strict | Strict |
| The two unions | Equal | Different |

For example, (k + 1, 0) witnesses strict inclusion at grade k in both systems. The theorem `equality_iff` proves equality of the unions exactly when p holds. The theorem `no_cutoff` fixes one separated system and produces a matching equal system for every cutoff.

This rules out a general inference from bounded observations of the reduction relation. It leaves open proofs that use further structure or reason about all grades at once.

## Indexed finite tests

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
