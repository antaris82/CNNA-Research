# Underrepresented analytic chains — scope-preserving recovery

## A01. A Response-derived geometry can fail the tree four-point condition and scalar trace renormalization

Source: `PHASE_III/Phase3_0108/RESEARCH_FINDINGS.md`, headings "Exact non-tree certificate and failed scalar trace renormalization" and the preceding definition; `Phase3_0109/HOST_EVIDENCE/CLAUDE_TO_CHATGPT_PHASE3_0108_HOST_REVIEW.md`. This is a selected scalar comparison form on finite shell-block observables. It is not the primitive Omega metric and not a canonical energy of Omega. With base p, partner f>p and cut-depth N, the reported derived coefficient for strict ancestor u of v at separation d is

`C=(p-1)(f-p)/(p²(f-1)); c_uv(N)=C² p^(1-2d)(1-p^(-3(N-|v|)))/(1-p^-3)`.

The offdiagonal formula is derived in the report from actual compression entries; the independent calculation in this audit starts from that closed coefficient formula. It does not reverify every operator-to-scalar step in the report. At p=2, f=3, N=3, exact grounded Laplacian inversion yields for the quartet (empty, 0, 00, 01) the opposite-pair sums 88064/305, 79872/305, 79872/305. The unique maximum violates the tree four-point condition. Finite Schur trace from N=3 to N=2 has ratio 61/40; from N=4 to N=3 has distinct nonzero-edge ratios 1597/1512 and 253/168. The same scalar rescaling cannot fit the latter trace. A non-tree resistance structure exists for this selected comparison, but no Sierpinski identification or physical spacetime follows. The actual independent exact calculation is `exact_counterchecks.py` and its log.

## A02. Mixed-arity scalar aggregation has unbounded cross-boundary rank

Source: `PHASE_III/Phase3_0109/RESEARCH_FINDINGS.md` (B) and `PHASE_III/Phase3_0110/RESEARCH_FINDINGS.md`, "Stronger all-arity rank consequence". The construction assigns a common scalar observable across selected arity forests; that identification is a model choice. For p>=2 define `K_p=(p-1)^2/(p^3-1)` and `M_k=sum_{p>=2} K_p p^(-2k)`. Along the zero-label spine all arities are eligible. Let H_n[i,j]=M_(i+j+1), i,j=0,...,n-1. For a real z,

`z^T H_n z = sum_{p>=2} K_p p^-2 (sum_{i=0}^{n-1} z_i p^(-2i))²`.

The sum converges absolutely: K_p is bounded, p^-2 summable and the polynomial is bounded on [0,1/4]. Every weight is strictly positive. If z is nonzero, its polynomial cannot vanish at every one of infinitely many distinct p^-2. Hence H_n is positive definite, of rank n. Finite truncation to p=2,...,M has rank min(n,M-1) by the Vandermonde matrix and positive weights. Independent exact tests of all 42 pairs n=1..6 and M=2..8 confirm the finite formula, but the infinite claim follows from the proof, not tests. A factorization through a fixed finite number r of separable linear cross-coupling channels would make every such submatrix have rank at most r, impossible for n>r. This is not a universal lower bound on nonlinear or approximate state reduction, and no global carrier map is inferred. It distinguishes per-arity simple tail elimination from all-arity aggregation; the latter's chosen comparison may need arbitrarily many exact linear channels.

Other analytic results in the same source (degree bound, trace formula, geometric remainders, positive comparison counting-l2 gap, higher-order lateral coupling) deserve separate entries and further source/host review. The previous report itself distinguishes them from the native wave generator and physical dynamics. No such gap has been transferred to the wave generator in this audit.
