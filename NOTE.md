# Why the D-class criterion works

See [the statements](README.md) and [the declaration map](CLAIMS.md). Write $s(x)=x^{-1}x$ and $t(x)=xx^{-1}$. A row, a column and their product form a triple. A complete mapping is a selection of triples covering each coordinate exactly once. We index the final selection by columns, then invert the column-to-row permutation.

## The order and the local tables

[Green](InverseCM/Green.lean) and [Ideals](InverseCM/Ideals.lean) start with regularity and pairwise commutation of idempotents. The chosen mutual inverse is unique. An arrow from $s(y)$ to $t(x)$ exists precisely when $x$ and $y$ are D-related. The formal quotient is checked against the definition using principal left and right ideals.

For D-classes $B,A$, the comparison $B\le A$ means that every idempotent of $A$ dominates some idempotent of $B$. This is exactly inclusion of the principal two-sided ideals. Strict increase uses proper inclusion. Distinct infinite D-classes with the same ideal remain distinct. They have no strict comparison in either direction.

In a finite D-class comparable idempotents are equal. The proof uses an arrow between them and an injective self-map of a finite set of arrows. Consequently two different comparable classes are strictly ordered if either is finite. A product $vy$ staying in the finite class of $y$ satisfies $s(v)y=y$. These are the finiteness facts needed here.

A restriction of $x$ is a row $v=xf$ for an idempotent $f$. Restrictions compose, and every row has a restriction in each strictly lower class. If $v,y,vy$ all lie in the same finite class, then $fy=y$ since $fs(v)=s(v)$. Hence $xy=vy$. This implication allows a higher row to stand in for the restricted one on the cells that are actually selected. It does not require a global map between groups.

## Necessity without a local hypothesis

Let $F$ be a complete mapping, $P(x)=xF(x)$ and $Q=P\circ F^{-1}$. Both permutations decrease classes weakly. At a finite class an exit for either permutation forces an entrance for the same permutation, by finite injectivity. If neither leaves, restricting $F$ and $P$ gives a local transversal. Every mark is therefore active, where a finite class is active if it has an exit.

Use the single point for each active finite class, and every expanded point of every infinite class. At an active point take one step each way using an entrance and an exit. Infinite endpoints of these steps carry the label of the actual element at height zero. At an infinite point simply step along its own vertical chain. The two functions have countable fibers. Reversing an incidence uses the inverse permutations and each point represents at most finitely many original elements. Vertical neighbors contribute only countably many possibilities.

[Chains](InverseCM/Chains.lean) decomposes the resulting undirected graph into countable components. In a component alternately fill missing successors and predecessors of a finite increasing matching. Strict iteration in the required direction supplies arbitrarily many choices. The final increasing permutation decomposes into integer orbits. This gives joint disjointness across all marks. This part adapts the earlier Clifford argument, with strictness required only next to finite classes.

## Reserves for infinite classes

Fix an infinite D-class $A$ of size $\kappa$. The arrows ending at any chosen object in it also have size $\kappa$. Indeed any $x$ in $A$ factors as $a^{-1}(ax)$, where $a$ and $ax$ both end at that object. Thus the square of the size of this set bounds $\kappa$, and the reverse bound on the set follows from membership. Taking inverses treats fixed sources.

This gives three full-size families. At a row $x$ from the same or a higher class take columns with a fixed target below $s(x)$. Multiplication by $x$ is injective there. At a column $y$ use rows with source $t(y)$. At a product $z$ take rows $r$ with target $t(z)$ and columns $r^{-1}z$. In every case both varying coordinates are injective. See [Wide](InverseCM/Wide.lean).

Merely leaving $\kappa$ unused rows might omit the choices needed at a particular column. [Reserve](InverseCM/Reserve.lean) gives each column and each product $\kappa$ separate requests in its own family, interleaved with $\kappa$ requests for arbitrary rows to donate. Process these in the initial ordinal of $\kappa$, always taking a fresh row. Earlier choices have size less than $\kappa$ even if $\kappa$ is singular. The rows outside the donor pool retain full-size choices at every column and symbol.

## Finite classes and restrictions along a chain

Read off the original classes visited by each chain. At most $\kappa$ chains visit an infinite class of size $\kappa$ and only one visits a given finite class. Each visited finite class has an infinite class above on its chain or infinitely many finite classes above on it. The same alternative holds below. Allocate disjoint countable sets of donor rows to the chains at an infinite class, with infinitely many for each lower finite request. A chain also has access to all rows of its finite classes.

On each chain choose a distinguished row $d_B$ in every visited finite class $B$.

* If an infinite class occurs above, infinitely many of its allocated rows restrict to a common row in $B$ by the finite pigeonhole principle. Use that common row.
* Otherwise all higher classes are finite. On any finite subchain one can start at the top and restrict downwards. By transitivity this respects all pairs. [Anchor](InverseCM/Anchor.lean) takes an ultrafilter on the finite subsets extending the tail filter. Each coordinate has a finite set of values, so the simultaneous choice respects every pair. Use these choices where there is no infinite class above. All higher classes there also use these choices.

Thus each $d_B$ has infinitely many available representatives from above. A representative from another finite class is always that class's distinguished row. No other finite row can be taken before its own class is filled.

The [finite test](InverseCM/Basic.lean) is automatic for an unmarked finite class by inverting its local column permutation. For a class with a single idempotent, left multiplication by $a$ permutes the class. Exchange the output at a chosen column $i$ with the output $bi$. Solve the resulting product assignment $p$ for each row as $g(y)=p(y)y^{-1}$. At $i$ the assigned row is $b$. Outside $i$ at most one column uses a row different from $a$. This is the reason for excluding $i$ from the injectivity comparison. A second occurrence of $b$ may be needed.

[Transfer](InverseCM/Transfer.lean) processes countably many requests per chain. A class request fills it if needed. A row request first fills its protecting class if necessary. If the row is still unused and needs placement, choose a fresh lower finite class. Only rows without a lower infinite destination on their chain are mandatory, so there are infinitely many candidate lower classes. The finite exclusions also avoid previous donations from the chosen class.

To fill $B$ with a specified higher row $r$, let $b$ be a restriction of $r$ to $B$ and apply the finite test with $a=d_B$. At the specified column use $r$. At every other occurrence of $a$ take a separate fresh representative from above. Elsewhere use the indicated local row. These local rows are distinct and still protected. For a fill without a prescribed row take any fresh representative of $d_B$ as $r$. The finite states retain every previous assignment.

## Completion and the finite residual question

An unvisited finite class is solved locally. Send each remaining finite row to a lower infinite class on its chain. Unused infinite rows stay in their own class. At size $\kappa$ there are at most $\kappa$ visiting chains each bringing at most countably many rows. The reserves above survive. The three-coordinate transfinite matching lemma now applies to columns, assigned rows and products, using [Infinite](InverseCM/Infinite.lean). [Assemble](InverseCM/Assemble.lean) verifies that every row has one destination and converts the resulting bijections back to a complete mapping.

[Factor](InverseCM/Factor.lean) adjoins an absorbing zero to a finite class, sending products that leave the class to zero. A product cannot leave and return because of the ideal inequalities and strictness at a finite class. The file checks associativity, the inverse semigroup laws, the precise nonzero D-class, and transport of its cell relation. [Reduction](InverseCM/Reduction.lean) shows that any failure of sufficiency would force a failure of the row test in a finite inverse semigroup with zero and one nonzero D-class. A failure of that test alone is not proved to imply a counterexample to sufficiency.

## Why marking individual idempotents fails

[Example](InverseCM/Example.lean) uses zero and the tuples $(n,i,g,j)$ with $n\in\mathbb N$ and the other entries bits. Multiply only if the block numbers and the two inner indices match. Keep the outer indices and add the group entries modulo two. All other products are zero. With $\oplus$ denoting XOR, the selected column and product are

$$
F(n,i,g,j)=(n,j,i,j\oplus g),\qquad
P(n,i,g,j)=(n,i,g\oplus i,j\oplus g).
$$

Both fix zero and have explicit inverses. They preserve D-classes, and every finite class passes the local transversal test. Yet $(0,0,0,0)$ is a maximal noncentral idempotent whose two-element local group has no complete mapping. An increasing integer chain cannot pass through its single finite point. The two covering prescriptions therefore give different answers.
