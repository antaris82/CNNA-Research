## Statement and scope

CL-48 / P54, native source commit `457c15b888cd63464ef87d68049ce981496ae14b`. For an actual crossed R249 base/deep pair, let $E$ be the named Haar completion's energy. A vector initially dark in the target projection can transfer at most $8E(x)/9$ into that projection under the other cut's single primitive reflection. The complementary energy is at least $E(x)/9$. In either direction, a pure output in the target implies that the input was zero. This scope is one bare reflection for the specified pair, not arbitrary anchors or multiple noncommuting crossings.

## Reuse and dependencies

The exact retained-energy identities are `p3ang_dark_deep_energy` and `p3ang_dark_base_energy`. Use the actual spectral coefficient `ffq_r249_lambda_le_third`, paired Cauchy–Schwarz `r61C_haarPair_cauchySchwarz`, the crossed meet `p3qm_crossed_meet`, and the existing reflection isometry and reminimization Pythagoras. The endpoint differs from `ff_foil_crossing_word_pure_requires_midpoint`: it proves a uniform numerical residual for the actual R249 family rather than a necessary algebraic midpoint condition for general words. No second crossing model is introduced.

## Derivation and countercheck

Write $P$ for the base and $Q$ for the deep projection, and $PQP\eta=\lambda\eta$ for the actual R249 mode with $P\eta=\eta$. On $\ker Q$, pair the input with $(1-Q)\eta$ rather than $\eta$; its squared norm is $(1-\lambda)\|\eta\|^2$. The exact feed identity then gives a squared transfer factor bounded by $4\lambda(1-\lambda)$. In the other direction the feed mode is $v=Q\eta$ (the meet part of $\eta$ vanishes); $Pv=\lambda\eta$ implies $\|(1-P)v\|^2=\lambda(1-\lambda)\|\eta\|^2$. Its normalization cancels the scale in the base energy formula. At $t=1/3$, $t(1-t)-\lambda(1-\lambda)=(t-\lambda)(1-t-\lambda)\ge 0$, and $4t(1-t)=8/9$. Pythagoras and preservation of total energy give the complement bound; the strictly positive coefficient then rules out a nonzero pure transfer. A hypothetical $\lambda=1/2$ does not give a positive residual bound; it is excluded by the actual arity estimate, not by projector algebra alone. No sharpness over the actual family is asserted.

## Primary sources

P. R. Halmos, *Two subspaces*, Trans. Amer. Math. Soc. 144 (1969), 381–389, [DOI 10.1090/S0002-9947-1969-0251519-5](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2 and its proof, pp. 384–385. The original paper's generic-position block has off-diagonal $CS$ with $C^2+S^2=I$, identifying the classical analogue of the $\lambda(1-\lambda)$ factor. The candidate uses the named native vectors and arity cap, not a classical CS-decomposition axiom or a priority claim.

## Implementation and build evidence

`CrossingResidual.lean` is an isolated native candidate. Lean 4.35.0; the two exact registered targets (1,062 dependency jobs) and isolated `lake env lean CrossingResidual.lean` exited zero. No full build or `lake check`. The unfiltered dependency log, commands and exits are in `build.log`. The exact candidate with appended probes for the eight public declarations also exited zero; see `axioms.log`. No Mathlib or classical choice. Public laws: `cl48_dark_{deep,base}_retained_upper`, `cl48_dark_{deep,base}_residual_lower` and `cl48_dark_{deep,base}_pure_forces_zero` in `LocalStar.Rootless`; constants `cl48NinthQ` and `cl48EightNinthQ` are exact rational definitions.

## Result and remaining obligations

Both directions and the requested uniform residual bound are proved in isolation. No blocking child obligation was found. Independent review and integration are outside this attempt. Multi-crossing words and sharpness are not settled by these bounds.

## Integration and paper placement

Part D2 (response dynamics), with the exact source anchors added to P54 on integration. A small dependent module is preferable to duplicating the spectral estimate, energy identities, or midpoint argument.
