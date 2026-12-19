# Paper H · When do neighboring responses keep each other active?

[Paper H](../README.md) · [Ordered passages](../passages/README.md) · [Native replay and finite checks](joint/README.md)

An upper action can enable a lower action and conversely. This holds for concrete preparations on the same Ω carrier. The continuation depends on whether the neighbor acts on a pending decision or on a new reading. **Even commuting blocks separate these cases.** A second result concerns scale. Two fixed neighboring sites can produce transient exchange, but no continuous nonconstant strong limiting trajectory by arbitrary interleavings. Three connected sites suffice for externally directed transport between fixed edges.

## 1. What actually changes?

At $2\to3\to9$ there are preparations with the same two signed rows, the same norm and identical future lower-only reads. A lower block changes an isolated upper first crossing from never to one. In a separate restart experiment the only legal trajectory on one open set is lower, upper, lower, stop. The upper step restores a depleted lower signal. Other preparations leave two legal continuations. [The projection calculation](COUPLED.md) also bounds the extent of this mechanism. On the orbit of the marked upper edge the signed return stays at least $7/23$ under every word in these two turns. A sequence of linked half-return budgets can succeed at most once.

For a second, exactly formalized test, evaluate the two own-turn previews and request the corresponding three-turn blocks. The inputs are four actual preparations with equal energy, mean and disagreement cost. Here an enabled block flips the neighbor's request while leaving its own unchanged.

| Schedule on the four inputs | Conclusion |
|---|---|
| Decide both, then execute all requests | Rest in at most two rounds |
| Check upper then check lower afresh | A three-sweep cycle away from rest |
| Execute one enabled block at a time | At joint readiness the next two blocks coincide, returning to the same full preparation |

[Mutual reads](MUTUAL.md) and [actual firings](FIRING.md) show exactly where the extra information enters. A fixed priority given by ancestry cannot alternate the two choices at repeated visits to the same state. One additional bit can. A sweep supplies a position in the checking order. Its three-cycle uses four issued blocks. None of these schedules monitors the interior of a three-turn action.

## 2. Can one mechanism account for time and measurement?

The serial sweep is reversible on this set but fails [affine extension](AFFINE.md). A common linear evolution cannot realize the four prescribed vector outputs at one common time. Even with a separate, initially fixed apparatus the [single-copy comparison](DETECTOR.md) forbids exact extraction of the two preview bits in the specified Gram realization. Mathematical access to the state and a detector observing it have different operational assumptions. No unique measured record follows from the stopping rule.

With another proposed rule, always taking the larger full displacement, [the available gains are bounded](SWITCHBUDGET.md). On the resonant pair strict changes of leader are finite. For a fixed upper input, the [exact handoff test](GREEDY.md) gives at most one switch for any fixed triple. At equal accumulated path length $\pi/2$, the two sequences of views $(q,q+1,q+2)$ and $(q,q+1,q+3)$ give signed returns tending to $0$ and $1/\sqrt2$. Neither an intrinsic priority nor a universal clock follows from the size of the local change.

The [equal-error-weight compromise at fixed energy](SPHERE.md) gives a different prediction. Under this nonlinear update the small common fixed component grows in relative weight. On maximal balanced triples the transition takes $\tfrac12 q\log q+O(q)$ steps, with a persistent phase dependence in that window. This is a concrete delay under a specified law. It is not a prediction of universal metastability or a probability of tipping to one side.

## 3. Where a common evolution can live

The discrete histories use finite views of the same countably branching tree. The operators already act on its named completion. We distinguish that use of a completion from convergence of the histories and from a classical limit. Algebraic finite tests of specified preparations require no arbitrary real comparison algorithm. Selecting an extremum over countably many neighbors or deciding all future crossings needs additional evidence. The following limit arguments use ordinary real Hilbert analysis, including compactness and diagonal choices.

* On [two neighboring sites](PAIR_LIMIT.md), every strong limit is one of eight sign choices. For a fixed or norm-converging input even controllers using the full state cannot give a nonconstant norm-continuous trajectory by such words.
* On a [fixed finite connected set](CONNECTED.md), exactly its internal edges can mix. Every orthogonal map there is synthesizable if external control and returns to smaller views are admitted. A common isometry whose two-row compressions are all self-contained strong pair limits must still be trivial under continuous evolution from identity.
* A list of weak limits at individual times does not ensure a single history with those interval propagators. At [bounded numbers of distinct widths](BLOCK_LIMIT.md) on any tested positive interval starting at zero, stationary weak interval limits forming a continuous semigroup cannot exhibit strict dissipation on the fixed connected set. The obstruction uses the dimension of inverse orbits. Arbitrary increases in the number of moves cannot replace the missing width diversity under these hypotheses.

The remaining test is a common execution on at least three connected sites with a record of how unfinished requests are carried. It must justify the decision times, exhibit a fixed observable mixing under refinement, and compare the **same history** before and after the region is enlarged. An open pair can exchange information with its surroundings. Treating every pair as a closed system instead would exclude the desired motion. An autonomous generator with positive spectrum, Lorentz covariance, the semiclassical correspondence and an exclusive event remain open.

## 4. Catalogue and scope

| ID | Material | Status of this submission |
|---|---|---|
| CL-253 | [MutualReadDraft](MutualReadDraft.lean), [FiringDraft](FiringDraft.lean) | Native preview and event rules |
| CL-254 | [Actual crossing tests](COUPLED.md) | Analytical |
| CL-255 | [SwitchBudgetDraft](SwitchBudgetDraft.lean), [choice](GREEDY.md) | Native family bounds and analytical classification |
| CL-256 | [AffineReadDraft](AffineReadDraft.lean), [detector](DETECTOR.md) | Native sum obstruction and analytical comparison |
| CL-257 | [SphereMeanDraft](SphereMeanDraft.lean), [delay](SPHERE.md) | Native variational identities and analytical limits |
| CL-258 | [Pairs](PAIR_LIMIT.md), [connected sets](CONNECTED.md) | Analytical |
| CL-259 | [Interval rank](BLOCK_LIMIT.md), [connected sets](CONNECTED.md) | Analytical |

These are open, unsealed obligations. They extend CL-222, CL-227, CL-231, CL-234–238, CL-242–245 and CL-248–252. The inventory search included native turn, mean, energy, word, switching and order results and catalogue obligations. Existing conflict and power estimates supply inputs. The earlier confluence theorem imposes order restrictions absent here. No candidate adoption, independent workflow acceptance, integration or paper release is asserted.
