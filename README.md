# Complete mappings of inverse semigroups

**Literature update · 24 December 2026.** The original proofs here use a finite row replacement test for sufficiency. The [follow-up development](https://github.com/QingCaiA/inverse-cm-row-replacement/tree/9f2d8292dc567091058bdf190cbd26d0c0dd3232/unconditional) supplies the unrestricted chain criterion by combining the reduction with the Hall–Paige theorem. Its six entry declarations were replayed relative to pinned compiled libraries. The files of this earlier archive are unchanged.

[中文说明](README.zh-CN.md) · [Proof guide](NOTE.md) · [Claim index](CLAIMS.md) · [Priority review](PRIORITY.md) · [Verification](verification/check.txt)

**Partial answer to [Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.2, p. 59](https://arxiv.org/pdf/2608.25092v1#page=59).** There is an unconditional necessary condition for every inverse semigroup. It is sufficient on a class strictly containing all Clifford semigroups. The remaining step in this approach reduces to a specified question about finite inverse semigroups.

A complete mapping of $S$ is a bijection $F:S\to S$ for which $x\mapsto xF(x)$ is bijective. We assume regularity and pairwise commutation of idempotents. Cardinalities are arbitrary.

## The criterion

Use Green's D-classes. Compare classes by proper inclusion of their principal two-sided ideals. Distinct classes generating the same ideal are never strictly comparable.

1. In a finite class $B$, retain exactly the products $xy=z$ with all three entries in $B$. Mark $B$ if its retained table has no transversal, meaning no selection covering each row, column and symbol exactly once.
2. Represent each finite class by one point. For each infinite class $A$, use one separate copy of the integer chain for every element of $A$. Different copies within that class are incomparable. Between classes use the strict comparison above.
3. Ask whether there are pairwise disjoint strictly increasing copies of $\mathbb Z$ in this expanded order whose union contains every mark. Unmarked points may be skipped. An empty family is allowed.

[Every complete mapping forces this cover](InverseCM/Results.lean#L17). [The cover is equivalent to existence](InverseCM/Results.lean#L35) **if every marked class has a single idempotent**. There is no such requirement on infinite classes or on finite classes that already have a transversal.

### A more general finite test

For each marked $B$ and every ordered pair $a,b\in B$, allow arbitrarily many copies of row $a$ and one extra copy of row $b$. Can one assign a row to every column, using the extra copy of $b$, so all products lie in $B$ and run through it exactly once? Each original row other than $a$ is available at most once. An original row may be unused. The test includes $a=b$.

[The equivalence holds whenever this test passes](InverseCM/Results.lean#L21). The test is automatic on a single-idempotent class and on any class with a local transversal. A [finite reduction](InverseCM/Reduction.lean#L18) proves that any counterexample to unrestricted sufficiency would force a failure of the test in a **finite inverse semigroup with zero and exactly one nonzero D-class**, that class marked and having multiple idempotents. We have neither proved the universal finite premise nor found a counterexample to it. The general inverse case remains open here.

### Consequences and an obstruction to using individual idempotents

* If [every D-class is infinite](InverseCM/Results.lean#L62), a complete mapping exists. More generally, existence follows whenever the marked set is empty.
* Under the test, if [the marked set is countable](InverseCM/Results.lean#L65), a separate chain through each mark suffices. If [there are finitely many D-classes](InverseCM/Results.lean#L69), each mark needs an infinite class strictly above and one strictly below, and that suffices.
* [A countably infinite example](InverseCM/Example.lean#L235) has a complete mapping and no marked D-class, but a maximal noncentral idempotent with a two-element local group that fails. Marking individual idempotents by their groups as in the Clifford setting gives a false negative.

The [earlier Clifford result](https://github.com/QingCaiA/clifford-complete-mappings/tree/b7a0d88a2e30fd809ff2c9f11e5d4b40bf71c0d6) had central idempotents. The [Rees project](https://github.com/QingCaiA/infinite-complete-mappings/tree/31ae92f15a9f50e2100881b326443da220796659) treated single Rees tables and supplied matching and gluing tools. This project retains the chain method, replaces the levels by D-classes and constructs enough compatible restrictions and surviving local rows across those classes. See the [comparisons](PRIORITY.md) for precedents. No claim of global priority, first formalization or peer review is made.

## Reproduction

Use Git, Python 3.10 or later, and Lean via elan. In a fresh checkout run

```sh
git clone https://github.com/QingCaiA/inverse-complete-mappings.git
cd inverse-complete-mappings
lake exe cache get
python verify.py
```

The [toolchain](lean-toolchain) uses Lean 4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and seven transitive dependencies. To reuse an already built package directory with those revisions, set `INVERSE_DEPS` to its path in place of the cache command. The verifier checks all eight revisions and tracked status. It builds the project in a new directory using `lean -j1 -DwarningAsError=true`. Use `python verify.py --record` to regenerate the transcript and SHA-256 hashes.

[Audit.lean](Audit.lean) prints all 89 public theorem signatures and axiom dependencies, and checks the transitive union over every local declaration. [Replay.lean](Replay.lean) submits the local declarations to Lean's kernel in a fresh environment containing only the external imports. The [recorded run](verification/check.txt) passed for **21 modules, 386 declarations, 247 theorem declarations**. The complete axiom union was `propext`, `Classical.choice`, `Quot.sound`. No local axiom or unsafe or partial declaration is allowed. Some definitions are noncomputable to avoid producing executable auxiliary declarations. Their terms are checked. The replay trusts Lean's own kernel and the pinned external imports. It does not independently implement the kernel or rebuild mathlib.

This is AI-assisted research. Earlier proofs and verification utilities adapted from the two linked QingCaiA repositories are identified in the [review](PRIORITY.md). Neither repository is a dependency.
