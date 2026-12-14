# CL-47 / P51 and P52 — complete history rank and exact fixed-prefix radius

## Statement and scope

Claim base d963716efc16d8b648dfba601e95129e7c85c71f, published reservation ae3c205825184a057c05e306e84c92c419b4aeb4, Lean 4.35.0. Classical comparison, within the pinned Mathlib bridge. The real norm and module live on the actual native named completion, with no change of carrier or operator. Real scalar evaluation agrees with native energy: the squared norm equals realValue of omegaHaarCompletion_energy.

P51: For any base node, fixed cut and fixed finite word of primitive reflections, restrict to any finite-dimensional real linear subspace whose initial regional projection is zero. The finrank of the range of its complete vector-valued regional history is bounded by the number of crossed letter occurrences. If the history distinguishes all states in the subspace, its dimension cannot exceed that count. The time-zero read is included; after the last read the linear sequence is padded with zeros, which preserves equality of these fixed-length histories. Marks label occurrences, not merely distinct cuts.

P52: For each cutoff m, prefixRead is the actual residual-data function restricted to n <= m. PrefixGuarantee r quantifies over all (possibly nonlinear, discontinuous) decoders and all input states of norm at most one. prefix_minimax proves one is the least uniform bound attained by a decoder; prefix_every_decoder_has_unit_error exhibits an input of norm exactly one with error at least one for every decoder. This is the exact minimax statement without relying on a real-valued supremum of an unbounded error set.

## Reuse and dependencies

- Phase3_0182.GenesisPrimitiveHistoryCapacity: LocalStar.Rootless.ffPrimitiveHistory, ffPrimitiveProbeData, ff_primitive_history_scalar_factor and ff_primitive_actual_marks on the same word/cut. Phase3_0152.PrimitiveWordSupport supplies p3psMarkedCount and p3psCrossingMarks.
- Phase3_0154.ExteriorPackets supplies ff_reflection_add and ff_reflection_scale; actual cut linearity comes from omegaHaarCompletion_reminimize_add/scale.
- Phase3_0182.GenesisCofinalComplements: LocalStar.Rootless.ffCofinalData, ff_cofinal_bank_unit, ff_cofinal_bank_prefix_blind and ff_cofinal_bank_tail_full. Phase3_0181.GenesisComplementReconstruction supplies ff_reconstruct_residual_zero_iff. The full family's injectivity and state-dependent approximation are already native; they are not reproved here.
- The scoped real-core construction adopts the carrier portion of Dot's CL-86 OmegaRealCarrier candidate (commit history preserves its source); it is inlined in a separate namespace for independent replay, not an import of an unintegrated candidate. Bridge.RealEvaluation and the native module laws give the actual operations.
- CL-21b remains open and concerns finite rank and stability of reversal support on selected quaternionic blocks. Its endpoints are not available nor needed here. The kernel comparison proves the full history bound directly; the analogous endpoint-support theory does not substitute for it. No matching formalization of this history-rank statement or antipodal minimax statement found in the cited production modules or catalogue.

## Derivation and countercheck

The probe map evaluates a finite list of pairings in the actual comparison scalar. Injectivity of realValue converts equality of evaluated probes to native equality. Since initial projections agree on the dark subspace, native scalar factorization gives inclusion ker(probes) ⊆ ker(history). The two rank-nullity identities and the scalar output dimension yield the rank bound. Linear-map injectivity implies full rank when the actual history list separates states. A cut with its flag true has a crossing; a false flag cannot mark any crossing. Repeated occurrences all count; no independence or sharpness of the rank bound is asserted, and redundant probes are allowed.

For the prefix through m use the native bank mode of age m. Unit energy gives norm one. The conditional kernel identity and linearity show the mode and its negative have identical (zero) prefix data. Their distance is two. A decoder sees identical data and must use one common output, so the triangle inequality forces at least one error to be at least one. Ignoring the data and returning zero gives a uniform error at most one. The distinction between fixed prefix and full cofinal family is essential. The zero-crossing case is included in P51. The comparison script tests exact ranks under rational row factorization and antipodal radius under rational Euclidean controls; these are independent model checks, not a second proof on the native carrier.

## Primary sources

R. E. Kalman, “On the General Theory of Control Systems”, Proceedings of the First IFAC Congress, 1960, pp. 481–492, §6, equations (47)–(48), [primary paper scan](https://www.control.utoronto.ca/~broucke/ece557f/kalman.pdf#page=7). The checked passage connects finite output histories to span of transported covectors and states an independence criterion for complete observability in its time-invariant, single-output setting. The present proof uses a finite fixed reflection word (not necessarily iterates of a single map), actual cut-projection history, and a crossing-based count; it does not transfer Kalman's dynamical hypotheses. The unit-radius argument is given directly and makes no independent novelty claim.

## Implementation and build evidence

HistoryAndPrefix.lean defines the scoped real-core instances, actual history linear map, and nine probed endpoints: history_eval, history_rank_bound, history_injective_requires_crossings, mark_count, actual_word_history_bound, core_norm_sq, prefix_bank_antipodes, prefix_every_decoder_has_unit_error and prefix_minimax. See build.log and the raw axioms.log. Targeted pinned Mathlib bridge builds and isolated replay pass; allowed axioms only propext, Classical.choice and Quot.sound. exact_control.py and exact_control.log record the independent rational comparison. No full build or integration is claimed.

## Result and remaining obligations

The exact P51 and P52 comparison scopes are covered, pending independent review. No new required child obligation was found. CL-21b is a separate open problem, not a blocker for these endpoints. No assertion for adaptive words, arbitrary finite observations, arbitrary detector data, or strengthened physical interpretations.

## Integration and paper placement

Place the rank and minimax comparisons in the existing Mathlib bridge. When CL-86 or an equivalent real-core bridge is integrated, reuse one common scoped core construction after checking definition and instance equality. Preserve P51/P52's exact hypotheses and record these as comparison results for Paper E, not as completed native paper claims or event laws. Independent review, countercheck, integration and documentation remain required.
