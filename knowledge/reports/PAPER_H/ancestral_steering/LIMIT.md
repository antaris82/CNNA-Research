# A nonzero asymptotic response imbalance under conservative steering

Proposed CL-295. Follow the fixed G_eta of STEERING, eta=±1/7. Distinguish a limiting mathematical Wold row read from an irreversible detector record.

## 1. Asymptotic relative response survives

Write delta=1/7, r=sqrt(delta²+eta²), d=delta/r, h=eta/r, lambda±=1±r. In the paired (minus,plus-return) frame at each b, rate projectors are (I±(d Z+h Y))/2. Since eta!=0, lambda± and the remaining rate 6/7 are distinct. For original x_epsilon at row a, let Q=epsilon f0/sqrt(2) and P=sqrt(3/8) f0 (minus and plus). The paired plus partner v_a=R u_{a,-} has zero initial coefficient. Let b=A_e(a), M even, s=p(a) sigma_{k_M} real. Define c_b=<v_b,x(E)> and m_b=<u_{b,-},x(E)>. Then the minus coefficient at a at time t is

    Q_t= sum_{sign=±} A_sign exp(-i lambda_sign E t) Q,
    A_sign=(1+sign*d)/2,

and the plus coefficient at a is

    P_t=s sum_sign exp(-i lambda_sign E t) [B_sign c_b+sign*i*h*m_b/2]
         + exp(-i(6/7)Et) (P-s c_b),
    B_sign=(1-sign*d)/2.

This uses orthogonality of return columns and (P_+−RR*) residual; no assumption that the only initially occupied plus row is a. Both m_b and c_b are L². The component c_b may contain current plus and other ancestor plus coordinates. Exactly those strict ancestor rows on its return path with even distance n from a (0<n<M) contribute, because all targets have even distance from b. Any such row carries the old f_n(E) profile with n even. On the half band the Chebyshev profiles of even parity are mutually orthogonal (full symmetric semicircle orthogonality, divided by two). In particular ∫ f0 f_n=0 for even n>0. Hence

    ∫ f0 c_b = s sqrt(3/8),      ∫ f0 m_b=0.

The off-rate terms in 2 Re ∫ conjugate(P_t) Q_t vanish as t→±infty by Riemann--Lebesgue, with L¹ products by Cauchy--Schwarz. The matching-rate sum ∑A_sign B_sign=h²/2 gives exactly

    lim <X_a>=epsilon (sqrt(3)/2) p² h²/2,
    lim <Z_a>=epsilon (3/7) p² h² = epsilon (3/14) p²  (eta=±1/7).

Every row has p>0, so its original label sign survives in the asymptotic local Wold response imbalance under this alternative conservative and swap-covariant law. This is different from the earlier law HB, under which this particular initial current-row label imbalance dephases to zero. It is also different from the previous common C_rel read (do not reuse its old limit under a changed G). The asymptotic signed signal is small, not an eigenvalue ±1: p²<= (1/8)(7/36)=7/288 because M>=2 and all nonfinal branch squared weights are at most 7/36; therefore the uniform bound is |lim <Z_a>|<=1/192. The all-spine example M=2 has p²=1/64 and |lim|=3/896. Signals tend to zero on long side paths. Both signs of eta give the SAME limiting magnitude; flipping m_b alone changed the initial slope but not the limiting signal (the ancestor m_b cross integral is zero). No irreversible formation of a new exact record: the microscopic group is unitary, fine information is retained, no exclusive trigger or Born rule. Local row means Wold-ladder support, not a finite physical region.

## 2. Time effect and realization

G_eta is positive and its B_eta acts only on Wold multiplicity, constant in E, with the four rates above. Thus the original fixed Fourier monotone effect M_clock of MONOTONE still has

    F_x(t)=sum_lambda integral_{-lambda t}^infty p_{x_lambda}(s) ds,

where x_lambda is the new rate projection and p is the nonnegative Fourier norm-square density. All rates positive: strict monotonicity on every normalized state by compact spectral support and nonvanishing-on-interval of the Fourier transform, with limits 0 and 1. At t=0 it is the SAME M_clock and original edge state, so F_e(0)=1/2 still holds. Do not assume each new rate-resolved density is even; positivity/monotonicity not dependent on that. The initial slope is >=(1-sqrt(2)/7)||J e(0)||²; from MONOTONE's n=0 component lower bound this is uniformly >=(1-sqrt(2)/7)(29/36)/(8 pi²) for original edges. No local physical clock or event calibration follows.

By MIX and REALIZATION's finite frame approximation, the chosen real orthogonal G_eta group is strongly approximable for each fixed t by positive native words, since B_eta commutes the derived complex structure and K B_eta is bounded real skew-adjoint. No extraction/execution of a new actual word; same old energy only at limit, no uniform native finite-word claim. In an omitted descendant cone containing b, both u_{b,-} and R u_{b,-} have Wold support entirely below b and their pair reduces H and B_eta, with full E band for each new rate. Every finite native word fixed on such cone therefore has operator-norm distance >=2 sin(min((1+sqrt(2)/7)|t|,pi/2)) from V_eta(t). This is an actual strong vs uniform boundary. The remaining selection obligation is to derive a response-controlled update with this structure (or an inequivalent one) without the externally chosen return rule/the coupling sign. Reversibility and the conserved-record obstructions remain.
