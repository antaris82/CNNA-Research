# CL-103 / EW-RG5 — Exact missing-cut effects on the native sibling chart

## Statement and scope

Fix a native rootless anchor (o) and local arity \(p=\mathrm{r249P}(k)\ge2\). Put (m=p-1), \(v_j=\mathrm{ffMCSibV}(o,k,j)\), and let (V) be the rational span of all sibling vectors, with the actual completion energy pairing. The full finite inventory is `Child.enum (r248Arity k)`. It has no duplicates, contains every label, and has depth exactly the native arity. Put (c=m/p). On (V), for retained (L) and omitted (K) partitioning that inventory, define
$$
   D_K=I-p^2P_{\rm base}\sum_{i\in L}P_i
      =c\sum_{j\in K}v_j\langle v_j,\cdot\rangle.
$$
The right side is a sum of rank-one effects, not in general an orthogonal projector. If (0<d=|K|<p), its rank is (d), with nonzero spectrum (1) repeated (d-1) times and ((p-d)/p) once. On (V) the zero eigenvalue has multiplicity (p-1-d). Empty omission is zero; full omission is the identity on (V).

## Reuse and dependencies

The public source interfaces `ff_mc_sibling_compressed`, `ff_mc_sibling_chart_compression`, `ff_mc_sibling_collective_eigen`, `ff_mc_sibling_contrast_eigen` and `ff_mc_sibling_chart_gram_read` bind the result to actual R249 cuts. Reuse `r249_eval_pair`, `r249_amp_selected`, `r249_amp_other`, `ff_foil_adjacent_native_lambda`, `p3b_finite_linear_sum_pair` and `Child.nodup_enum` / `Child.mem_enum`. The unbuilt ChatGPT drafts `RecordComplementDraft.lean` and `GramRankClosureDraft.lean` supply the starting derivations for signed read and scaled spectral action, separated here from CL-102 and checked in this attempt. CL-56 provides related root-simplex independence and group structure, not the actual retained-cut normalization; CL-99 concerns the coefficient residual. CL-51 treats orthogonal outlet arms, not this nonorthogonal sibling frame; CL-105 is the separate decoder obligation.

## Derivation and countercheck

The actual Gram entries are 1 on the diagonal and (-1/m) otherwise. At full enumeration the collective vector vanishes by the chart energy identity and definiteness. Translate every coefficient by minus its mean without changing the state; the contrast action then shows that the normalized full cut sum fixes every (rational) chart state. Every rational finite linear combination of sibling vectors is represented by full enumeration, assigning coefficient zero to unused indices. On each basis vector, normalized compressed cut action uses (p^2\lambda=m/p), where (\lambda=m/p^3). Lift by linearity and split the full sum by a nodup covering partition; the proof uses equal membership rather than a particular concatenation order.

For proper (K), its chart is injective on its listed coordinates: a vanishing chart forces (p f_j=\sum_K f); summing gives ((p-d)\sum_K f=0). Its Gram is therefore nonsingular (the same row argument applies directly), and its image is the (d)-dimensional range of (D_K). In those coordinates the action is exactly (I_d-J_d/p), with (J_d f=\mathbf 1\sum f). The direct sum of zero-sum coordinates and the constant line has dimensions (d-1) and 1 (for the first one use (e_i-e_d)); dividing by the positive integer (d) implements its decomposition. The complement orthogonal to the range exists already algebraically by the invertible rational Gram, and (D_K) annihilates it. The dimension of (V) is (p-1): any (p-1) siblings are independent, and the final one is minus their sum. Thus the spectrum, rank and multiplicities require no spectral completeness assumption. The trace is (d(p-1)/p) for all (d), also by summing the traces of the (d) rank-one terms, and tends to (d) for fixed (d). The singleton coefficient tends to 1 without renormalizing the effect. For (p=2) the two opposite unit vectors yield identical effects (I/2).

Let (0<d<p), (r=p-d) and (w=\sum_{i\in L}v_i=-\sum_{j\in K}v_j). The norm square is (rd/m); reads are (-r/m) (omitted) and (d/m) (retained). Dividing each weighted read square (c\langle w,v_j\rangle^2) by this energy gives (r/(pd)) on each omitted index and (d/(pr)) on each retained index. Their totals are (r/p) and (d/p). If (d=1) the omitted share is (1-1/p), with total leakage (1/p); if (d>1) all omitted labels have equal shares tending to (1/d) at fixed (d). In particular there is no exclusive label for (d>1) in this family, even though it uses one collective vector. At fixed \(p\ge3\) and given singleton omission, its share exceeds (1/2); the binary case ties. Nothing in this proof supplies a missing label dynamically.

For an arbitrary unit chart state the weights (c\langle x,v_j\rangle^2) are nonnegative and sum to 1. This is the energy ledger of a tight-frame effect family. The individual effects are not an orthogonal record decomposition (distinct (v_i,v_j) have a nonzero Gram entry); the existing orthogonal buffer arms are different readout maps. Identifying them, introducing a sampling law, or treating the weights as frequencies does not follow.

The exact rational check constructs the actual balanced amplitude arrays with energy pairing (c\sum x_i y_i); it tests the full identity on 9,840 exact vectors, 1,020 covering partitions of all sizes, 4,052 spectral vectors, and 1,020 trace instances. It includes tests of all normalized read fractions in those partitions.

## Primary sources

Thomas Strohmer and Robert W. Heath Jr., “Grassmannian frames with applications to coding and communication,” *Applied and Computational Harmonic Analysis* 14(3), 257–275 (2003), [DOI](https://doi.org/10.1016/S1063-5203(03)00023-X), [author version](https://arxiv.org/pdf/math/0301135), Corollary 2.5 and following Gram calculation: an (m+1)-vertex regular simplex is a uniform tight frame in dimension (m), with vanishing Gram row sums in the regular orientation. This is prior frame geometry, not a premise or novelty claim for native compression. John J. Benedetto and Matthew Fickus, “Finite Normalized Tight Frames,” *Advances in Computational Mathematics* 18, 357–385 (2003), [DOI](https://doi.org/10.1023/A:1021323312367); publisher abstract checked for the general finite-frame context only.

## Implementation and build evidence

Pinned baseline: `88ced57ca843661d2501541a4e89548e65488737`; reservation: `232f5a2cc12b344ee6806c57e67c0b00db5b1177`. Lean toolchain is pinned to 4.35.0. The proposed isolated chain is `C103Gram.lean` → `C103Frame.lean` → `C103Ledger.lean`. The dimension, multiplicity, trace limits, and normalized ratios above are analytic corollaries of the coefficient action and signed read/energy identities, not separate kernel theorems. The cold targeted dependency build passed (1,108 jobs), the three isolated modules replayed on the pinned detached checkout, and all 28 public declaration probes use at most propext and Quot.sound. See build.log, axioms.log and replay.txt. dependencies.log records the terminating dependency lines and hash of the full cold transcript. The candidate itself emitted no warnings or errors.

## Result and remaining obligations

The target concerns the rational sibling chart only. It does not assert an identity on the global completion, an inter-anchor physical transport, primitive synthesis of the compression, or a mechanism producing a record or sampling one event. The singleton gap motivates the existing CL-105 decoder; what determines an omitted label is in the existing Paper E formation track, not a repeated or blocking child of CL-103.

## Integration and paper placement

Paper E, EW-RG5 (E-W1 / E-W2 / E-W5 / E-W6 / E-W8 / E-W9): record the actual finite effect identity and distinguish it from both the zero-read orthogonal hyperplane of CL-102 and the independent orthogonal outlet energy ledger. Integration requires independent review and the usual catalogue and host receipts. No physical probability or public release is asserted.
