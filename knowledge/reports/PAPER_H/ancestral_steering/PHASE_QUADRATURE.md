# Ancestor phase: transient sign reversal and a stable conjugate read

## Statement and scope

Historical unsealed analytic continuation of proposed CL-294, with a consequence for CL-295. Author: ChatGPT. Source-only research pin `d7847176539d7e06b98cf2a12efbd36e5196b3f5`; current main observed at start `aef227abb5deb717cbe622e61c28ab56e2a137cb`. Catalogue registration and reservation are not claimed. Keep the existing registration target immutable; this is a separate supplement for the actual task once registered and reserved. No new task ID, native generator, kernel build, independent verification, or measurement postulate is claimed.

Retain the conditional weighted shift, H, J0, Wold spectral carrier, B, even-return partial isometry R and G_eta = H(B + eta i(R-R*)) from GLOBAL_TIME, MULTIPLICITY, RECORD, SYMMETRY, STEERING and LIMIT. Henceforth delta=1/7, eta=+delta or -delta, r=sqrt(delta²+eta²), d=delta/r and h=eta/r. The generator is strictly positive in the sense B_eta >= (1-r)I and H is injective positive; H is not bounded below by a positive constant on the full spectral band. Neither this generator nor its choice of sign has been derived as the executed native law.

At any actual row a of the axis-zero carrier, let b=A_e(a), M>=2 the first even selected ancestor distance, p the corresponding forward product of the old weights, sigma its first selected edge sign, s=p sigma, and chi=(-1)^(M/2). Existence of b and M comes from ANCESTRY, column isometry from SYMMETRY; these are antecedent analytic premises, not new kernel results. Let x=x_epsilon (epsilon=±1) be the original sibling edge input, and x'=J_b x obtained by flipping just the sign of its ancestor-minus ladder. These normalized inputs have identical current Wold row and old joint H/G spectral distributions. J_b is a comparison preparation, not a native actuator.

## Reuse and dependencies

On the flat half band 0<E<2 use f_n(E)=U_n(E/2) f0(E), f0²=sqrt(4-E²)/pi. All f_n are real, and the even profiles are orthonormal. Current-row plus/minus coefficients are P=sqrt(3/8) f0 and Q=epsilon f0/sqrt(2). The a-minus return ladder has zero initial partner coefficient; the b-minus coefficient is m_b=s chi f_M/sqrt(2), which is real. Set v_b=R u_{b,-}; its target coordinate at row a is s. The only other contributions to c_b=<v_b,x(E)> come from strict ancestors a_n that are strict descendants of b and targets of the even-return rule. Their distance n above a must be even, because the total distance M and their distance M-n from b are both even. Every such coefficient is a real multiple of (-i)^n f_n, so c_b is real. The original paper's pinching formula in LIMIT already allows these contributions; do not incorrectly replace c_b by sP. The new phase-difference identities eliminate c_b exactly.

## Derivation and countercheck

In each ordered pair (minus,return) the rate matrix and its exponential are

    B_eta = I + delta Z + eta Y,
    Y = [[0,-i],[i,0]],
    exp(-it E B_eta) = exp(-it E) [cos(rEt) I - i sin(rEt)(d Z+h Y)].

This follows from the anticommutation of Z and Y and d²+h²=1. Each pair has rates 1±r, all positive. The complementary rates 6/7 and 1 are unchanged. J_b changes only m_b, not c_b or the a-minus pair. Therefore with theta=rEt,

    Q_t = exp(-it E)(cos(theta)-i d sin(theta)) Q,
    P_t(x)-P_t(x') = 2 s h m_b exp(-it E) sin(theta).

Define X_a=|plus><minus|+|minus><plus|, Y_a=-i|plus><minus|+i|minus><plus| (matrix above in the DIFFERENT order plus,minus), and Z_a=(4sqrt(3)/7) X_a, the prior projector difference. The new read L_a=(H/2)Y_a is self-adjoint and contractive, because H is bounded by 2 and commutes with the Wold row read. It uses the same fixed energy multiplier at every row; no ancestor-depth-adapted spectral filter.

For an observable O let D_O(t)=<V_eta(t)x,O V_eta(t)x>-<V_eta(t)x',O V_eta(t)x'>. The inner product is linear in its second entry. The difference of the off-diagonal products is exactly

    conj(P_t(x)-P_t(x')) Q_t =
       epsilon h p² chi f0 f_M sin(theta)(cos(theta)-i d sin(theta)).

Consequently, for ALL real t (no Taylor approximation),

    D_Z(t) = (4sqrt(3)/7) epsilon h p² chi ∫ f0 f_M sin(2rEt) dE,
    D_L(t) = -epsilon h d p² chi ∫ E f0 f_M sin²(rEt) dE.       (1)

All integrals in this report are over [0,2]. Both differences initially vanish. The negative control eta=0 gives zero identically; x and x' differ only in the hidden ladder. Both coupling signs remain equally admissible under the earlier reduced symmetries.

### Exact odd half-band moment and initial slope

Using E f_M=f_{M-1}+f_{M+1} and the substitution E=2cos(theta), direct product-to-sum integration on the half band gives for odd n,

    ∫ f0 f_n = (2/pi) sin(n pi/2)(1/n+1/(n+2)).

For positive even M this yields

    chi ∫ E f0 f_M = -8/[pi(M-1)(M+3)].                     (2)

Bounded E justifies differentiation in (1). Thus

    D_Z'(0) = -epsilon 64sqrt(3) eta p²/[7pi(M-1)(M+3)].

This is twice the original slope in STEERING, because the flip reverses that slope. This independently checks its sign and coefficient. Integral (2) is also checked with exact polynomial arithmetic: U_M(E/2) has rational polynomial coefficients, and pi times each odd half-band weighted moment is rational by E²=4u and the beta-integral recurrence.

### The transient response difference necessarily reverses sign

F_M(E)=f0 f_M is absolutely continuous on [0,2], with an integrable derivative (the endpoint square root has an integrable singular derivative). F_M(2)=0 and F_M(0)=2chi/pi. For alpha=2rt>0, integration by parts gives

    ∫ F_M sin(alpha E) = F_M(0)/alpha
                         + (1/alpha) ∫ F_M' cos(alpha E).
    lim_(alpha→∞) alpha chi ∫ F_M sin(alpha E) = 2/pi.

The limit follows from the Riemann–Lebesgue lemma on the L¹ derivative. Accordingly

    lim_(t→+∞) t D_Z(t) = epsilon 4sqrt(3) eta p²/(7pi r²).

For nonzero eta this has the opposite sign to D_Z'(0), for EVERY actual row. Continuity then guarantees at least one zero crossing at positive time. This is not a monotone alignment or reinforcing law. It concerns a difference between phase-flipped inputs, not monotonicity of either separate population. The late difference tends to zero. Earlier LIMIT's asymptotic label-dependent imbalance is not contradicted.

### The hidden phase survives in another asymptotic read

Expand sin²=(1-cos(2rEt))/2 and apply Riemann–Lebesgue to the L¹ product E f0 f_M. Equations (1)–(2) imply

    lim_(|t|→∞) D_L(t) = epsilon 4 h d p²/[pi(M-1)(M+3)].

For eta=±delta, hd=±1/2, so the exact limit is

    lim D_L = ± epsilon 2 p²/[pi(M-1)(M+3)] != 0.

The old read Z_a loses the difference of these two preparations; the conjugate, energy-weighted row read retains it. No external clock, adjustable energy window, or ancestor-dependent operator definition is needed beyond the inherited conditional group and the row label. This is not a finite regional read; H and Wold lifts act globally. The signal is not a discrete eigenvalue. From p²<=7/288 and M>=2 follows |lim D_L|<=7/(720 pi), and the bound is attained by admissible comparison geometry M=2 with nonselected-weight maximum at label 2 followed backward by a selected label. The signal tends to zero for long unselected ancestry; no uniform positive lower bound.

### Stronger countercheck: identical NEW joint energy/rate distributions

For the b pair the initial coordinates (m_b,c_b) are real by the even-return geometry proved above. Both spectral projectors Pi_±=(I±(dZ+hY))/2 have squared amplitudes

    (|m_b|²+|c_b|² ± d(|m_b|²-|c_b|²)
       ± 2h Im(conj(m_b)c_b))/2.

The last term vanishes. Flipping m_b changes neither spectral weight at any E; all other rate sectors are unchanged. For the original sibling x and its sign-flipped preparation, the joint spectral measures of H and G_eta are therefore identical, not just those of H and old G. This stronger result is conditional on the actual even-return path and the original edge input. For complex c_b the mixed term can be nonzero; the matrix control includes that counterexample. Since neither H nor the new energy resolves the rate multiplicity, the nonzero limit of L_a detects a relational sign within that multiplicity, not a shift of the energy distribution.

The bounded operator 

    Lbar_a = sum_(lambda) Pi_lambda L_a Pi_lambda

commutes with H and G_eta. By direct-integral expansion and Riemann–Lebesgue its initial expectation difference equals the asymptotic L_a difference. Thus a conserved global read separates the inputs already before evolution. The new result is a stable accessible-in-the-comparison quadrature, not creation of information out of nothing, nor construction of an actual protected finite detector record. Lbar_a need not be row-local.

### Exclusive record obstruction for this particular preparation pair

The two sign-flip preparations satisfy <x,x'>=1-2||m_b||²=1-p²>0 (the normalized f_M has squared norm one). A common isometry preserves that overlap. Hence it cannot put them into exactly orthogonal records. This is a separate, elementary obstruction for the phase-flip pair, NOT a claim that the original sibling inputs e_(a,0),e_(a,1) are nonorthogonal (they are orthogonal). All real t groups are reversible. The difference in the two read values is not an exclusive single outcome or a probability law.

## Primary sources

Read the original HTML of Seth Lloyd, *Quantum controllers for quantum systems*, arXiv:quant-ph/9703042v1 (1997-03-23), introduction/abstract, https://arxiv.org/html/quant-ph/9703042v1 . The coherent feedback loop keeps sensor, controller and action quantum-coherent. It gives useful context for fixed phase-sensitive Hamiltonian interaction, not a derivation of the particular Omega return or a measurement event.

Read the original HTML of M. A. Nielsen and I. L. Chuang, *Programmable quantum gate arrays*, arXiv:quant-ph/9703032v1 (1997-03-18), equations (1)–(5) and the orthogonality argument following (6)–(10), https://arxiv.org/html/quant-ph/9703032v1 . Their exact gate programming assumes separate initial program and data registers and a common processor acting correctly on every data input. Those assumptions are not made here; the phase-pair overlap obstruction is proved directly, and no general programmable processor is claimed. No novelty inference.

## Implementation and build evidence

Run `python3 control-phase-quadrature.py >control-phase-quadrature-result.json`. The control computes exact rational half-band moments independently of the trigonometric formula; independently diagonalizes five-coordinate multiplicity matrices representing the two return pairs and the orthogonal current-row plus residual, compares pointwise and integrated reads to (1), checks the commutator slope and degenerate-rate pinching, and checks spectral equality and its complex-coefficient negative control. The finite matrices allow an extra real even-profile term in c_b to check elimination of the other ancestor contributions, rather than approximating the full Omega Hilbert space as five-dimensional. Initial guessed time 10 in the sign-crossing control was already after the crossing; the initial positive unadjusted sine is tested at 0.1 instead and t=10 is retained as a late sample. The analytical sign proof is independent of the sampling. 50 exact rational integral checks and 9,160 matrix and numerical checks passed; maximum absolute comparison discrepancy 2.785e-16 (rounded upwards). Results in the adjacent JSON; no Lean, lake, native proof build, or exact full replay in this environment.

## Result and remaining obligations

The analytic comparison portion of the proposed task is strengthened: exact finite-time difference, verified initial slope and sign reversal, stable conjugate read despite identical old AND new energy distributions, and a precise overlap obstruction for the hidden-phase pair. This is a historical unsealed derivation, not candidate_ready, acceptance, or a registered task reservation. The earlier conditional scalar calibration, specific even-return operator and chosen G_eta remain inputs. The next derived-only step is to connect the native signed birth blocks of AUTONOMOUS_BIRTH to an actual full executed interaction that fixes a common generator and its sign. A time parameter and energy-weighted Wold read still do not derive physical time or an exclusive irreversible measurement event. Do not duplicate CL-294 or CL-295; incorporate this supplement under the actual registered task IDs after canonical replay and independent review.
