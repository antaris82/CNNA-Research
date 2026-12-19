## Statement and scope

CR-dot-9ff1d87b698045a3964ee1f93d53bbbc, child of CL-213, claim 8f6fe66af1604af2aaf470f234e41ce8. Claim baseline 627a07e4e1bc8b0b07c834ce88d40d0ad31061b7; isolated replay on its event-only child f534a5cbebee6de05814c550539482583c5db24e. On the named Ω energy carrier at pin p, keep the same node and child label. Let q be the actual arity of the **target** adjacent chart, so its crossing projection admits q+1 labels. For any primitive word, any number of steps and any anchor locations, if every cut has at most q labels it cannot implement the prescribed chart transfer on the signed unit detail. It has a nonzero, exactly bounded error in energy; exact realization of the target would require a cut admitting a larger alphabet. This does not claim that a larger alphabet suffices, that it is unavailable in Ω, or that a tested finite arity changes Ω itself.

## Reuse and dependencies

PrimitiveWordEval.p3psWord is the actual chronological fold. Reuse ff_every_cut_omits_large_label from ExteriorEdgeDecoding, omegaHaarCompletion_reminimize_omittedEdge_zero, p3az_root_extra_edge, ff_foil_adjacent_normalizes, ff_foil_adjacent_transport_chart and p3_edge_coord_energy_le. Compare PrimitiveWordSupport's conditional target silence (a cut and pulled-back finite tests) and FoilPrimitiveFeederBoundary's disjoint/nested commuting word obstruction (different target, different hypothesis). Paper H EdgeOrderDraft.lean gives the fresh-edge coefficient for one chart, not primitive-word preservation or the exact successor transport comparison. G730 treats a different target commutator on a shifted/disjoint tip. The old-alphabet bound here depends on omission of a specific oriented edge, not on all cuts commuting with a target projection.

## Derivation and countercheck

At a fixed edge excluded by a cut, its projection contributes zero, so the primitive reflection negates that coordinate. Therefore zero stays zero under any length of word whose cuts omit that edge. Choose the first fresh label of the target crossing projection on the selected child. It is omitted by both old-chart projections and by every cut with at most q labels. The transported unit detail has nonzero read there, by the native extra-edge law and the normalizer. The square of that read bounds the energy of the difference from below. A constructive scan of the finite cut list shows that a matching word must contain a larger cut.

Analytical real-value comparison (not an additional Lean convergence endpoint): at target arity q, λ=(q−1)/q³ and the unnormalized edge coefficient has magnitude (q−1)/(q(q+1)). The squared normalized read is q(q−1)/((q+1)²(1−λ)), hence at least 2/9 for q≥2: subtracting 2/9 from q(q−1)/(q+1)² gives (q−2)(7q+1)/(9(q+1)²). The exact normalized square tends to one as q increases. Thus these old-alphabet words cannot even approximate the target with vanishing energy error. The native theorem gives the exact symbolic squared-read lower bound, not a separately Lean-proved limit or uniform rational simplification. controls.py checks the arithmetic exactly over 4096 arities; it does not enumerate primitive words.

## Primary sources

Project production sources named above and Paper H, CLOCK.md §3 and TRANSPORT.md, https://github.com/antaris82/CNNA-Research/blob/627a07e4e1bc8b0b07c834ce88d40d0ad31061b7/knowledge/reports/PAPER_H/order/CLOCK.md . Compare P. R. Halmos, Two Subspaces, Trans. AMS 144 (1969), 381–389, Theorem 2, DOI 10.2307/1995288, checked in the reproduced original text. Its generic-position normal form concerns a pair of orthogonal projections; it does not identify a primitive word that transports distinct Ω arities or prove the fixed-edge support statement. No external theorem is needed for the native proof.

## Implementation and build evidence

SuccessorSupport.lean is unregistered. Isolated Lean 4.35.0 replay from the exact reservation, with copied local cache: targeted Lake build (1125 jobs, including cache replay) and lake env lean SuccessorSupport.lean both exited zero, with no warning. Full commands and raw logs are included. Seven public proof endpoints were probed; omits_of_label is axiom-free and the others use only propext and Quot.sound. No native_decide, sorry, admit, Classical or new axiom. Neither a full project build nor independent review was performed.

## Result and remaining obligations

Partial for the linked change. Exact no-go and a quantitative obstruction for every old-alphabet word, uniform in word length. No determination of existence, optimal length or convergence for true refinement-dependent primitive words admitting fresh labels. That is already within this CR; no redundant child. No claim about physical time, preferred orientation of the full response, or Lorentz covariance.

## Integration and paper placement

Paper H, §3 of the construction-order supplement, adjoining CL-213. If independently approved, keep this separate from production until integration and retain the actual cut bound and extra edge in the statement. No active module, Lake registration or canonical catalogue table was changed.
