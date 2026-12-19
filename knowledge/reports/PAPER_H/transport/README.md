# Paper H supplement · Transport of the signed discrepancy

[Paper H](../README.md) · [Frustration](../frustration/README.md) · [Admissible mixed words](../reactivation/WORD.md) · [Native checks](joint/README.md)

The [earlier identity](../frustration/GLOBAL.md) recovers each edge coordinate as half a limiting discrepancy. The aggregate on every fixed unit equals one. This identity is kinematic. In particular it remains true for the identity dynamics. To test transport we must follow the signed coordinates through actual changes of state and specify when to compare them.

## What changes under a turn?

For a root edge $e$ and a selected descendant edge along its branch with source at depth $h\ge1$, the new signed coordinate after one turn is $-2(1-1/q)^2 q^{-h}$. This gives genuine transfer at all selected depths. A turn is already a collective response. Interpreting it as a causal nearest-neighbor clock tick in the bare tree metric would require an additional argument.

On the joined resonances, an upper turn followed by a lower turn sends squared weight $1/36$ onto the fresh edge. The reverse order gives zero there. Three lower turns restore the first child row while the full state still differs. Six restore the state. This is reversible loss of information in one readout. It does not produce an exclusive measurement event.

## What can a single fixed edge time?

Use the same root edge as preparation and probe. Two later signed samples predict the even-step returns under one repeated turn. For repeated alternating **double** turns at two stars, the new analytical four-dimensional reduction gives two nonconstant frequencies. Four signed samples after initialization determine both. For arities $q,q+1,q+2$ the phase increments are asymptotic to $4\sqrt2/q$ and $4/q^{3/2}$. Averaging over one measured fast period recovers the slow cosine with limiting amplitude one half. Reversing the order of the two blocks leaves the entire scalar return sequence unchanged, even though the states can differ.

## What kind of continuous evolution is possible?

A moving preparation need only converge weakly for the comparison theorem on units. Some energy can be absent from every fixed readout in the limit. A different construction using long controlled words produces a nontrivial strongly continuous rotation on **fixed** edges at the sampling times. It uses positive turns, different positions and widths, and returns to smaller views within a word. It lies beyond both the single-star obstruction and the short-word estimate. Its controller chooses the addresses, order and angle. For an individual intervening turn, the condition for two adjacent prefix limits to agree at an onto strong limit is that the active root eventually leaves each fixed node.

Thus an observed clock, a chosen group of maps and an autonomous law are three distinct claims. The derived signals do not fix a universal scale, a physical time orientation, a positive-energy Lorentz-covariant generator or a unique detector event. A sharper next test would derive a word or an observation rule from ordered construction data, with no supplied angle, and compare the resulting signed histories on several excited regions. Erasing label order imposes an [additional symmetry](RELABEL.md) with its own obstruction.

## Canonical handoff

The six items are open tasks. The Lean files are unsealed author drafts. Each analytical step beyond the indicated Lean scope is included for independent verification and subsequent formalization. No change to a pending claim, integration or paper approval is requested.

| Task | Native draft or analysis | Review boundary |
|---|---|---|
| CL-241 | [Transfer](TRANSFER.md) · [EdgeTransferDraft.lean](EdgeTransferDraft.lean) · [Joined example](FINITE.md) | Native one-turn columns. Analytical radial reduction, order sensitivity and deeper read. |
| CL-242 | [Return](RETURN.md) · [EdgeReturnDraft.lean](EdgeReturnDraft.lean) · [Fixed-edge limit](CLOCK.md) | Native prediction, chord and resonance. Analytical trigonometric identification and weak limit. |
| CL-243 | [Adjacent double turns](CHAIN.md) · [Two rates](JOINT.md) · [Filtering and order](FILTER.md) · [TwoScaleDraft.lean](TwoScaleDraft.lean) · [OrderBlindDraft.lean](OrderBlindDraft.lean) | Native conditional scalar algebra and equality of both signed return histories. Analytical four-dimensional reduction, rates and averaging. |
| CL-244 | [Diagonal comparison](MOVING.md) · [MovingReadDraft.lean](MovingReadDraft.lean) | Native weak convergence theorem with unit inputs. |
| CL-245 | [Long words](MIX.md) · [Relabeling](RELABEL.md) | Analytical existence under external control and separate conditional symmetry test. |
| CL-246 | [Individual turns](MICRO.md) · [MicroscopicDraft.lean](MicroscopicDraft.lean) | Native adjacent-limit criterion and row test. Application to compact time windows is analytical. |

The reuse search covered the native projection and energy sources, the CL-215–240 draft chain and the replayed obligations. The experiment with a fixed input edge differs from tracking a moving active plane. Repeated alternating blocks and multiscale words differ from a single use at each successive arity. No claim is made on the separate successor transport work under CL-213.
