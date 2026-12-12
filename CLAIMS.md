# Claims and exact statements

All names belong to `InverseCM`. The [audit log](verification/check.txt) includes the elaborated signatures, individual public theorem dependencies, global dependency audit and replay. The [proof guide](NOTE.md) explains how they fit together.

## Mathematical objects

| Concept | Definition or verified identification |
| --- | --- |
| Complete mapping on the original carrier | [HasCM](InverseCM/Basic.lean#L12) requires both bijections. [intrinsic_cm](InverseCM/Intrinsic.lean#L95) transports them in both directions. |
| Inverse semigroup | [Inverse](InverseCM/Green.lean) assumes an associative operation, regularity and pairwise commuting idempotents. [back_unique](InverseCM/Ideals.lean#L8) identifies every mutual inverse with the chosen one. The carrier has no size restriction. |
| D and the ideal preorder | [DClass](InverseCM/Green.lean#L123), [Fibre](InverseCM/Wide.lean#L19), [dc_eq_ideals](InverseCM/Ideals.lean#L68), [dc_le_ideals](InverseCM/Ideals.lean#L95). Principal right and left ideals are xS and Sx. The two-sided ideal is SxS. The order is on D-classes, with no assumption D equals J. [finite_strict](InverseCM/Green.lean#L233) requires just one finite endpoint. |
| Marking | [marked_iff](InverseCM/Results.lean#L12) quantifies over two permutations of a whole finite D-class. [intrinsic_cell](InverseCM/Intrinsic.lean#L81) uses actual multiplication. Products leaving the class cannot be selected. |
| Row replacement | [Flexible](InverseCM/Basic.lean#L18) quantifies over every ordered pair of rows a,b. The designated column i may depend on both. Outside i, equal assigned rows other than a force equal columns. Row b may also be used once outside i if b differs from a. No coverage of the local rows is required in this auxiliary test. [Pass](InverseCM/Criterion.lean#L9) demands this only on marks. |
| Expanded order and cover | [Point, Rise, Cover](InverseCM/Basic.lean#L53). The type class `One` here merely picks a representative. On finite classes the point's proof field forces this representative and integer zero. On infinite classes one may use every element and integer. One injection on all pairs of chain index and integer certifies disjointness. Strict increase on consecutive pairs suffices by `rise_trans`. |

## Conclusions

| Statement | Formal location and limits |
| --- | --- |
| Every complete mapping forces a simultaneous cover | [inverse_necessary](InverseCM/Results.lean#L17), [through_required](InverseCM/Reduction.lean#L10). No row test, finiteness assumption or centrality. |
| The converse holds under the finite row test on marks | [inverse_iff](InverseCM/Results.lean#L21). [criterion](InverseCM/Criterion.lean#L11) is the abstract version for all tables satisfying the displayed laws of [Table](InverseCM/Basic.lean#L31). [invariance](InverseCM/Criterion.lean#L18) compares two passing tables on identical ordered fibers with identical marks. |
| A concrete subclass needs no further row test | [single_bad_iff](InverseCM/Results.lean#L35) assumes any two idempotents of a marked D-class coincide. Each class has an idempotent by `dc_surj`, `src_idem` and `dc_src`. [single_flexible](InverseCM/Intrinsic.lean#L102), [local_flexible](InverseCM/Basic.lean#L23) and [central_single](InverseCM/Results.lean#L39) prove the inclusions. |
| No marks suffice, in particular when all D-classes are infinite | [no_marks and all_infinite](InverseCM/Results.lean#L57). No hypothesis about the maximal subgroups. |
| Individual chains suffice for countably many marks under Pass | [inverse_countable](InverseCM/Results.lean#L65) allows uncountably many unmarked classes. [countable_finite](InverseCM/Criterion.lean#L46) works in the original preorder for countably many classes all finite. |
| Finitely many D-classes under Pass | [inverse_finite](InverseCM/Results.lean#L69) requires, for each mark, an infinite class strictly below and another strictly above. [through_between and finite_levels](InverseCM/Criterion.lean#L66) give the table form. |
| A remaining sufficient premise concerns finite semigroups alone | [zero_reduction](InverseCM/Factor.lean#L201) and [finite_reduction](InverseCM/Factor.lean#L215) transport the test. [from_finite](InverseCM/Reduction.lean#L18) explicitly includes the premise for the marked, multiple-idempotent, sole nonzero class. [finite_obstruction](InverseCM/Reduction.lean#L37) is the contrapositive implication. It proves neither the universal finite premise nor existence of a failure. |
| Direct idempotent extension fails | [IdemCover](InverseCM/Example.lean#L136) uses the same point and rise definitions on the idempotent order with local groups [FixedAt](InverseCM/Example.lean#L116). [twinInverse](InverseCM/Example.lean#L41), [twin_counterexample](InverseCM/Example.lean#L235) and [twin_unmarked](InverseCM/Example.lean#L258) check countable infinitude, the semigroup hypotheses, the mapping, a maximal noncentral idempotent with local failure, failure of this cover and absence of D-class marks. Thus the subclass above includes a non-Clifford example. |

## Proof dependencies

* [Necessary](InverseCM/Necessary.lean#L223) adapts the two-permutation argument. [Chains](InverseCM/Chains.lean) supplies the previously checked countability and orbit arguments. [Layout](InverseCM/Layout.lean#L24) extracts chain capacity, uniqueness and the two tail alternatives.
* [Wide](InverseCM/Wide.lean#L56) covers each fixed coordinate of an infinite class. The row statement includes higher rows. [Reserve](InverseCM/Reserve.lean#L85) retains enough choices per column and product. [Anchor](InverseCM/Anchor.lean#L12) supplies a simultaneous compatible choice for finite fibers on a chain. [Donors](InverseCM/Donors.lean#L74) combines them.
* [Transfer](InverseCM/Transfer.lean#L80) tracks which rows can be used before their own block is solved. [Finite](InverseCM/Finite.lean#L42) verifies the extension hypotheses. [Infinite](InverseCM/Infinite.lean#L157) fills the residual infinite blocks using the earlier matching lemma. [Assemble](InverseCM/Assemble.lean#L216) proves sufficiency.
* [Factor](InverseCM/Factor.lean) checks the cut-down multiplication, associativity, inverse property, nonzero class, equivalence of cells and transport of the row test. All proofs, including private helpers, are included in replay.

The development uses a common arbitrary universe for the carrier and chain index, with a concrete small type for the example. It contains no theorem removing the finite premise in the unrestricted converse. Literature attributions and observations about priority are bibliographic statements.
