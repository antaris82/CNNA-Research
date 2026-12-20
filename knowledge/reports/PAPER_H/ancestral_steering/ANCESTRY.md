# Actual backward chains and the quantitative cost of immutable ancestry

Proposed CL-292, unsealed analytical supplement to CL-290. The conditional weighted shift, H, J0, Wold spectral carrier, B and G=HB are from GLOBAL_TIME, SPECTRAL_CLOCK and [MULTIPLICITY](../conserved_reference/MULTIPLICITY.md). No new kernel test. The actual native coordinate axis is TreeN.zero; no universality over arbitrary re-labellings or physical interpretations claimed.

## 1. Close the prior conditional ancestor premise for the actual labelled carrier

The exact definitions in `GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean` are `OmegaNode`, `omegaStep`, `omegaParent`, `omegaIncoming`; (lines 823–842) and parent/child identities (lines 990–1013); `H1bBackwardEnd.lean` (lines 7–78) gives `omegaParentIter`, the common backward-tail result, and its compatibility with `omegaDescend`. An OmegaNode axis is either `.spine z` or `.side z c off w`. Every parent iteration on a nonempty `w` removes the head, the side node with empty word has parent `.spine z`, and all spine parents stay on the spine. For axis TreeN.zero every incoming spine label is 0. Thus the backward incoming labels are eventually constantly zero for EACH vertex in this labelled carrier. For a side node with word length m, after m+1 parent steps it is on the spine. In particular, both the first selected ancestor and the first EVEN selected ancestor below exist. No finite global depth bound follows (side words may contain arbitrarily many labels >=2). The native source describes the spine direction as a chosen coordinate, not physical global distinguished direction. This deduction uses the actual axis-zero carrier, not any assertion about all possible local relabellings of abstract omega.

Let a_0=a and a_n=parent^n(a). Write k_n for the label of the edge a_n→a_{n-1}, n>=1. Let selected mean {0,1}; sigma_0=1,sigma_1=-1. Then N=min{n>=1 : k_n selected} is finite, and M=min{even n>=2 : k_n selected} is finite. Computing either from a finite side word followed by zeros needs no undecidable search in this coordinate model.

## 2. Optimal mathematical guards commuting with H and G

Use the exact sibling states x_epsilon=e_{a,0} or e_{a,1}, epsilon=+1 or -1. In the flat E representation write the minus block as epsilon u(E)+v(E), where u=f0(E)u_{a,-}/sqrt(2) and v is the common ancestor residual in the minus block. All other B-blocks of the two states coincide. For n>=1 define q_n=w0 product_{j=1}^{n-1} w_{k_j}; the contribution of the n-th ancestor to v exists iff k_n selected and is

    v_n(E)=sigma_{k_n} q_n (-i)^n f_n(E) u_{a_n,-}/sqrt(2).

Different rows are orthogonal; f_n(E)=U_n(E/2) f0(E), with f0²=sqrt(4-E²)/pi and ||f_n||_L²(0,2)=1, as in SPECTRAL_CLOCK. Hence u and v are fiberwise orthogonal, ||u||²=1/2, and ||v||²=(1/2) sum_selected n q_n².

For any effect 0<=A<=I commuting with BOTH H and G, A is decomposable and B-block diagonal (RECORD §3). Its read difference is 4 Re ∫ <u,A(E)v> dE; since u⊥v, applying ||2A-I||<=1 gives an absolute upper bound 2∫||u|| ||v||. This is attained by the fiberwise rank-one projection on (u/||u||+v/||v||)/sqrt(2) wherever both are nonzero, zero otherwise. The measurable disjoint support and direct-integral construction justify this comparison; no operational finite reader or Born rule is assumed. The optimal gap is exactly

    Delta_a=2 integral_0^2 ||u(E)|| ||v(E)|| dE.

Moreover a possibly unsharp effect A=(I+D_opt)/2, with D_opt the fiberwise matching self-adjoint swap of the two normalized directions (zero on complement), gives expectations (1±Delta_a)/2. Thus the optimal worst squared-norm/read error over general jointly conserved effects is (1-Delta_a)/2. A sharp deterministic guard with both errors zero is impossible unless Delta_a=1. These are mathematical energy fractions, not detector probabilities.

## 3. Explicit universal ceiling and depth-dependent signal

For selected labels w0²=w1²=1/8; all other w_j²<=7/36 (the increments of (1-1/q)² decrease for q>=2; max at branch j=2). For any label sequence, the discounted selected count sum_n 1_selected(k_n) product_{j<n}w_{k_j}² <=8/7: prove by finite backward induction using the invariant bound L=8/7, since 1+(1/8)L=L for selected and (7/36)L<L otherwise. Pass to increasing nonnegative sums. It follows ||v||²<=1/14 and Delta_a<=1/sqrt(7). If N is the first selected ancestor, the same computation starting with q_N gives ||v||²<=4 q_N²/7. In particular

    Delta_a <= sqrt(8/7) q_N <= (1/sqrt(7)) (sqrt(7)/6)^(N-1).

A single ancestor supplies a lower bound q_N I_abs(N), I_abs(n)=∫ f0|f_n|. Substitute E=2 cos(theta) to obtain (4/pi) ∫_0^(pi/2) sin(theta)|sin((n+1)theta)| dtheta. Use |sin y|>=sin² y and ∫ sin(theta) cos(2m theta)=1/(1-4m²) on this interval, m=n+1. Therefore I_abs(n)>= (2/pi)(1+1/(4(n+1)²-1))>2/pi. In short

    (2/pi) q_N < Delta_a <= sqrt(8/7) q_N <= 1/sqrt(7).

All rows have Delta_a>0, but its infimum over actual rows is zero: take finite side paths of unbounded length with every label 2 before the ancestral spine. Any fixed finite lookback may miss all selected ancestor channels. Even on the best row no jointly conserved deterministic binary control can distinguish these two original siblings without a mismatch of at least (1-1/sqrt(7))/2. This stronger bound concerns **joint H/G invariance** and does not replace CL-290's H-only record bound. An observer resolving every ancestor mathematically can still fail perfect steering. Neither full spectral projection nor the energy/context-dependent optimal reader is claimed to arise from actual finite response words.
