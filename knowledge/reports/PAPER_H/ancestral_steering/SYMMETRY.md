# Local sibling swaps, an obstruction, and a covariant ancestral return

Proposed CL-293. Retain the derived labelled axis-zero carrier and weights, the actual row-contrast directions u_{a,+},u_{a,-} and B eigenvalues 6/7,8/7 of MULTIPLICITY. This is classical Hilbert comparison, not a new native kernel assertion.

## 1. Why directly coupling distinct minus rows selects an orientation

A local sibling swap tau_s interchanges the whole 0 and 1 cones at vertex s by matching identical subsequent words, fixes s and everything outside the cones, and changes no other outgoing label under its transported coordinates. The native unique labelled child and descendant path results guarantee a bijection on those two cones. Its edge permutation Γ_s preserves the prior weight distribution (w0=w1), S,S*, K,H,J0 and B. It maps a row a to tau_s a. On u_{a,+} it has no sign, on u_{a,-} the sign is - at a=s and + otherwise. Such swaps need not preserve spine-coordinate labels globally, but are valid weighted-graph automorphisms; no choice of axis or root is changed as a physical coordinate assertion. A swap at one vertex does not require globally swapping an all-zero backward tail to an unrepresented all-one tail.

Consider a bounded complex-linear operator A commuting with H,G and every Γ_s. By RECORD §3 it is decomposable, B-block diagonal. For distinct rows a,b choose s to be one not a strict ancestor of the other (if comparable choose the deeper one). Γ_s negates u_{s,-} and fixes the other's u_-; their Wold ladders are transported identically. Thus every corresponding off-diagonal matrix element is zero almost everywhere, since A invariant. Countability allows all row pairs simultaneously outside a null set. On the minus block A(E) is diagonal over rows. In particular a self-adjoint H/G/swap-preserving generator cannot move norm between minus row ladders; no direct phase-controlled same-rate ancestry transport in that protected sector. An invariant observable such as its own row occupation gives identical reads on x0 and x1 related by Γ_a. This theorem concerns linear operators respecting these specific invariances. It does NOT prohibit covariant steering in the label-sensitive outputs or a change of G while retaining H. It is also not a general no-go for nonlinear dynamical laws. A manually oriented cross-minus D_a is an admissible relational comparison read, not a scalar invariant under independent local swaps.

## 2. A return partial isometry with the correct swap transformation

Use ANCESTRY's first even selected distance M=M(a); let b=A_e(a)=a_M. Write p(a)=product of the old weights along b→a. Since the first edge is selected, p(a)=q_M. In forward order such paths have even length 2ell>=2, first label 0 or 1, every later odd position >=2, and all even positions arbitrary. Conversely any such path from b ends at a row whose A_e is b. Thus each source b has disjoint even-return target set from every other source, and every row has one source. The total squared coefficients per source are exactly

    sum_{a:A_e(a)=b} p(a)² = (1/4) sum_{ell>=1} (3/4)^(ell-1) = 1.

The first selected share is 1/4, unselected 3/4, all-label share 1. Define on W

    R u_{b,-}=sum_{a:A_e(a)=b} sigma_{k_M(a)} p(a) u_{a,+},
    R=0 on the orthogonal complement of the minus block.

The disjoint normalized columns give R*R=P_-, RR*<=P_+, R²=0. Extend by the existing Wold lift (the same operator on every E fiber). Hence H and J0 are conserved by constructions with R. The signed coefficient is from the FIRST selected edge leaving the source b. A swap at b changes this sign, exactly compensating the sign change of u_{b,-}; a swap elsewhere just transports the path with weight unchanged and the target plus direction always transforms without sign. The even stopping test involves only selected vs unselected labels and parity, so is preserved under these swaps. It follows Γ_s R=R Γ_s for each s, without choosing an orientation of a target minus direction. R is invariant, despite connecting distinct rows. It changes B-rate: B R=(6/7)R and R B=(8/7)R, and cannot commute G. Unlike a direct minus-to-minus transport its target is in a different symmetry representation.

This partial isometry is an explicitly constructed global weighted return operator, not a finite regional native turn. It introduces no new widths, tunable weights, or chosen marked vertex, but the use of even returns and the following coupling law are choices. Odd returns could also define a normalized column instead; the even rule is singled out here by the energy moment test in STEERING, **not** by a native selection theorem.
