# Paper H · Do the two resonances define a common clock?

**Research supplement, 19 December 2026.** [Paper H](../README.md) · [Earlier regional results](../local_global/README.md) · [Native checks](joint/README.md) · [Source baseline](https://github.com/antaris82/CNNA-Research/tree/808802db5c17bc38a8be85b8dd2e3bea8daad0f4)

**The two resonances join at an actual Ω child.** Three turns are the shortest positive interval at which the whole parent reading alone predicts its own future exactly, for every preparation, in either resonant star. The prediction is always a return. A repeating history cannot be reconstructed from the return alone. The shared child exposes a discrepancy that the two parent readings would miss.

An Ω node has countably many child labels. The finite arities specify which labels are admitted in each view. All projection and word comparisons below use one named real energy completion, including native transport between pins. The static Schur calculation and the conditional four-coordinate model are distinguished explicitly. These 17 Lean drafts are unsealed. The six catalogue tasks are checks to perform before acceptance. The analytical and physical discussion is separate from the kernel results.

## 1. Why three occurs twice

For the sum $E$ of all $q$ admitted child projections of arity $m>q$, parent projection $D$ and ordered turn $W=(2D-I)(2E-I)$, the collective compression has gain $\mu=(m-q)/(q(m-1))$. Exact prediction from the current parent observation at any positive stride requires $4\mu=1$. This gives the only two links $2\to3\to9$. A third is impossible, even with a change of root and stride. At either link $DW^3=D$ and $W^6=I$. [Return and cofinal obstruction](RETURN.md) · [Period and support](PERIOD.md)

At the ternary parent the [three sibling directions and the three orbit phases](ANGLE.md) have identical Gram matrices. Their identification fails an additional test. The pairing of a different sibling with the turned mode is $1/4$. The two intermediate phases have identical parent readings and opposite hidden parts with energy $3/4$ apiece for a unit input. This is a concrete sense in which a discrete history can appear incomplete in one view. The complete word still contains both phases.

## 2. What the shared node determines

| Experiment | Exact answer |
|---|---|
| Prescribe both parent readings after their triples | The identity realizes both on every input. |
| Prescribe the first child sum and the second parent after independently running $a,b$ triples | [Simultaneous consistency](TICKS.md) holds for all inputs exactly when $a$ is even. For $a=b=1$ the [shared probe](JOIN.md) gives incompatible pairings $0$ and $2$. |
| Apply both completed triples in succession | They commute and the product squares to identity. Interleavings of individual turns require a different proof. |
| Require a stable output preserving all invariant vector readings of that product | [The unique representative](TICKS.md) is the arithmetic mean of the two triple outputs. It is an orthogonal projection. It retains one component of the probe and erases the other. |
| Eliminate two adjacent free potentials with fixed exterior data | [The coupled Schur solution](SCHUR.md) retains a penalty for the difference between outer means. Independent averaging solves the joined problem precisely when those means agree. |

The construction distinguishes parent and child. An exchange symmetry of their outputs cannot simply be assumed. The stable-representative theorem gives a second route to equal weights, conditional on what must survive. It defines a retained response. It does not derive a dynamical law imposing that retention, a measurement probability or a unique detector event.

For a floating star with unit edges and terminal vector $a$ of length $q$, eliminating its center leaves $\sum_i(a_i-\bar a)^2$. The centered unit coordinate vectors have normalized pairings $-1/(q-1)$ off the diagonal. Indeed their squared norms are $1-1/q$ and their raw cross pairings are $-1/q$. This elementary comparison yields the ternary simplex angle. The constant direction has zero energy on this isolated network and the center is reconstructed as $\bar a$. Once two centers are joined, only a common shift of all potentials is immaterial. Both centers can be eliminated together if external terminals remain. Eliminating every parent in rootless Ω would leave no vertices as terminals. The finite proof makes no claim about an infinite Schur complement or a physical longitudinal field.

## 3. Where a clock can still be sought

* **Same root, increasing arity.** The [fixed-stride limits](TAIL.md) suppress hidden prediction error for *every* fixed stride. A tracked contrast on a growing time scale can retain a finite phase. Then the [worst hidden error](LIMIT.md) can remain maximal.
* **Outward cofinal views.** Every [fixed region](OUTWARD.md) eventually sees no change from turns farther out. Every finite word formed entirely of later turns converges strongly to identity on fixed inputs as its starting index recedes, even if its length grows arbitrarily.
* **A cumulative history.** Earlier changes can persist. The [exact limit test](HISTORY.md) requires the stabilized records and the full energy for a proposed limiting state. It supplies no choice of the operations generating the history.

These tests exclude an automatic identification of the three-turn return with a continuing physical clock in these protocols. They do not exclude an autonomous interaction repeatedly coupling old and new regions. A decisive next test is a specified law acting on the retained and discarded components together, with a nonconstant limit on compatible observations. Such a law would still have to justify its preparation, rate and comparison of clocks across regions. The [semiclassical and relativistic obligations](../OPEN.md) remain separate.

## 4. Review map

All paths in the [ordered Lean manifest](joint/sources.tsv) are relative to the repository root. Read each row together with its hypotheses and the direct imports in the named files.

| Task | New drafts | Scope and evidence |
|---|---|---|
| CL-221 | [StarPeriod](StarPeriodDraft.lean), [ParentReturn](ParentReturnDraft.lean), [RefinementChain](RefinementChainDraft.lean), [SimplexAngle](SimplexAngleDraft.lean) | [Period](PERIOD.md), [return and chain](RETURN.md), [triangles](ANGLE.md) |
| CL-222 | [JoinedStar](JoinedStarDraft.lean), [JoinedSupport](JoinedSupportDraft.lean), [StarSupport](StarSupportDraft.lean), [SharedTicks](SharedTicksDraft.lean) | [Probe](JOIN.md), [sibling](SHARED.md), [support](SUPPORT.md), [joint law](TICKS.md) |
| CL-223 | [MeanResponse](MeanResponseDraft.lean), [MeanProjection](MeanProjectionDraft.lean), [JoinedMean](JoinedMeanDraft.lean) | [Energy](MEAN.md), [projection assumptions](FILTER.md), [actual uniqueness](TICKS.md) |
| CL-224 | [JoinedSchur](JoinedSchurDraft.lean) | [Two floating centers](SCHUR.md) |
| CL-225 | [StarBound](StarBoundDraft.lean), [StarTail](StarTailDraft.lean), [CompoundTurn](CompoundTurnDraft.lean) | [Sharp estimates](BOUND.md), [limits](TAIL.md), [analytical scaling](LIMIT.md), [conditional compound control](COMPOUND.md) |
| CL-226 | [OutwardStar](OutwardStarDraft.lean), [LateWords](LateWordsDraft.lean) | [Geometry](OUTWARD.md), [strong convergence and histories](HISTORY.md) |

This supplement leaves the earlier tasks, submissions, profile revisions and integrated host sources unchanged. The native verification is targeted. No candidate adoption, independent candidate acceptance, external peer review or manuscript release is recorded by the supplement.
