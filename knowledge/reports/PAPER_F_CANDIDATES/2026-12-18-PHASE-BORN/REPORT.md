# Paper F: relative phase, sampling and the identity of a count

Research supplement to Paper F (Response identity), with a dependency on Paper E (actual exclusive event formation). Source baseline: CNNA-Research main 228c5019da4e2711b0665bb49dc6905cb844377e. Unsealed ChatGPT staging, pending adoption and targeted Lean replay. No paper release, physical selection, new source law or independent random trials are asserted.

## What is already established

- CL-51 and the detector-effect modules give positive, complete branch weights with a residual branch. `p59_three_positive_branches_fixture` has three simultaneously positive branch energies. An energy assignment with sum one is not an exclusive event.
- The calibrated DRP gives register energies proportional to squared amplitudes. `ff_drp_two_calibrated_rates_unique` identifies rates under positivity, quadratic dependence and the stated calibration. It does not derive a detector-to-counter transition. The fixed rational odd-grid run (CL-91) gives an exact single count per prescribed step and exact period counts. The proposed CL-120 branch at `c74e042` binds fixed rational weights by a conjunction; its external seed, transition and physical interface are still open. No duplicate of that target is proposed here.
- CL-109 gives `w = (x+y)^2/2` and `1-w = (x-y)^2/2` on the unit chart. From the axis, both record energies are strictly positive at every finite read. The angle-to-energy relation and the prescribed feed are actual native constructions; an exclusive event identity is not part of them.
- CL-57 proves uniform deterministic tick means for its specified rotations and continuous observables, with persistent correlations. CL-95 and CL-104 provide slow phase advance and outlet energy decay, respectively, in their separate constructions.

## Candidate statements

| Proposed obligation in this change | Draft | Claim and remaining checks |
| --- | --- | --- |
| CL-127 (native) | [VariableGridDraft.lean](VariableGridDraft.lean) | Lift the **existing** `ff_ew_grid_step` to an arbitrary finite list of prescribed numerator inputs sharing one mesh and initial interior complementary residue. Record the entire count trace; each entry is either (1,0) or (0,1), and the cumulative sum is the number of inputs. This differs from the constant-increment run of CL-91 and from a single serial shared-residue scan (proposed CL-124). |
| CL-128 (comparison) | [BinaryPhaseCounterDraft.lean](BinaryPhaseCounterDraft.lean) | Binary-arity CL-109 coordinate model with multiplier `(-3+i sqrt(7))/4`. Identify the protected register weights in this chart, derive exclusion of integer prefix totals at seeds 1/4 or 3/4, and derive one count per step in the floor-ledger comparison. Add the final adapter to the actual evaluated native orbit/feeder in a pinned comparison replay. This candidate uses classical real floors; it supplies no total native real drain. |
| CL-129 (comparison) | [SamplingMomentDraft.lean](SamplingMomentDraft.lean) | Exact second-harmonic identity for the phase-dependent detector weight; conditional moment transfer and exact outlet-weighted example. Bind the limit hypotheses to the CL-104 and CL-95 endpoints for the stated common tick convention before upgrading the limit to a code-bound endpoint. This does not identify a common oscillator–detector generator. |

### Binary clock countertest

The exact orbit in rational coordinates is `(x,y) -> ((-3x-7y)/4,(x-3y)/4)`, interpreted as `x+i sqrt(7)y`. The prefix mass is `N/2+sqrt(7)b_N` with rational `b_N`. Adding 1/4 or 3/4 never gives an integer: if `b_N != 0` it is irrational, otherwise the fractional part is 1/4 or 3/4. Hence the left/right floor totals sum to N under complementarity. Each is monotone because each increment lies in [0,1]. Their step differences therefore sum to one and are individually nonnegative. At seed 1/2 the first weight 1/2 produces (1,1) under parallel floor counting. The native source for the protected register energies is `c109_feeder_register_energies`; finite coexistence is `c109_axis_fed_records_both_lit`. Therefore the **count labels** in the comparison and the **positive register energies** in the native model have different joint histories. A physical map between them is an open requirement.

### Outlet-weighted second harmonic

For a unit phase z, `w=(1+Im(z^2))/2`. Uniform whole-circle phase sampling gives half because the second harmonic averages to zero. Geometric outlet-energy weights `(1-s)s^j` at phase `z^j`, where `s=a^2`, give second moment `(1-s)/(1-s z^2)` by the geometric series. In the conditional comparison matching one CL-104 step to one doubled CL-95 tick, with two sibling modes and positive orientation, `P^2(1-s)->16`, `P^2 delta->4`. With initial phase zero the second moment tends to `16/(16-8i)`, hence the left effect mean is 7/10, not the uniform-phase 1/2. Reversing the orientation conjugates the moment. The appendix test does not regard energy weights as observed click frequencies.

## Validation and registration

`controls.py` is an independent ordered-arithmetic check of the drafted recurrence and negative seed, plus a numerical convergence check of the weighted moment. Native/comparison claims, port identity, reset choice and physical event formation remain separate. Do not mark the drafts candidate_ready. The canonical author delta is staged for review with this handoff. The next eligible author should reserve the appropriate obligation, adopt the draft, run the exact pinned targeted build and axiom checks, and seal the candidate under the standard protocol. The older proposed CL-120 and CL-124 IDs are cited only as branch proposals where not present in the replayed catalogue.
