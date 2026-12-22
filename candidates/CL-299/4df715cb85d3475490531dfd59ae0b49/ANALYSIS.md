# CL-299: positive finite reference, carried comparison and disturbance

## Scope and stock

The actual native free step and its spectral symbol are already in ModeClock,
NativeMode, and the autonomous-collision report additive.md. The symmetrized
read B S + S B is already proved on a single real two-coordinate mode by
ClockAxis. The existing CL-293 enclosure lemma is reused; no new notion of
physical time is assumed. The primitive tree is not a smooth metric.
TreeZ below is a signed native *cell address* in the existing response
profile, and TreeN supplies finite depth/length. It is not a metric on Ω.

## Finite positive reference

With E²=p²+m², a²+m²=1, and the existing native free phase q,
d=1-E²=(a q.1)². NativeClockFilter reconstructs the original binomial
coefficients with native QStar and TreeN:
c(0)=1, c(n+1)=c(n)(2n+1)/(2n+2).
The exact recurrence, coefficient positivity, factor f_N(d)=sum c_j d^j,
monotonicity, and strict positivity of the scalar rate m f_N(d) for the
native gapped band are kernel checked. This uses ClockAxis.read_B, not
a stipulated velocity. The original analytic integral truncation bound in
additive.md is separately rechecked on rational samples, **not** claimed
as a kernel theorem.

ContractiveClock supplies a second, purely polynomial certification of
positive orientation, with a directly checkable finite error bound.
Let g_0=e, g_{n+1}=g_n+g_n(1-g_n²)/2 for 0<e≤1. Then
1-g_{n+1}=(1-g_n)[1-g_n(1+g_n)/2].
On e≤g≤1 the second factor is in [0,1-e/2]. The Lean proof gives
e≤g_n≤1 and
    0≤1-g_n≤(1-e)(1-e/2)^n.
Each g_n is e times a native even polynomial factor f_n(e²), built
by the checked recurrence. If m≤e, e*r=m, 0≤m, the read m f_n(e²)
lies between m and r, and its deficit to r is at most the displayed
geometric bound. No root extraction or classical completeness is needed
for this finite statement. At positive fixed e the bound tends to zero;
it is not uniform when e approaches zero. This alternative polynomial
is not the same as the binomial truncation: its degree grows faster,
so it is not a substitute for the original finite-range efficiency.
Only the original binomial stencil has the range bound below.

## Parity and compression

For the original filter the defect stencil on the full line is
D=a²(T²+2I+T^{-2})/4. RelativeClockStencil uses a coefficient parameter
a (here a denotes the *stencil coefficient* a²/4 in additive.md).
For any offset r pull a full profile back at 2j+r. Lean proves
pull_r(Df)=d_half pull_r(f) with half-step nearest-neighbor stencil.
It proves the identity for every native power and the complete
binomial filter, separately for either offset 0 or 1. A mask is
applied to input and output after forming the free polynomial. Its
pullback is exactly the compressed half-line polynomial with the
pulled-back mask. The finite support radius grows by at most N
half-separation steps, not by an assumed smooth distance.
Masking each intermediate step need not equal final masking: the
native two-coordinate swap example gives Q B² Q=Q and Q B Q B Q=0
on a nonzero even coordinate. The external exact stencil fixture
gives 6 versus 4 at a singleton boundary after two powers. This
example is not itself the interacting Ω collision.

## Native time-window and actual carrier

NativeClockFilter replaces the List-indexed window by a TreeN recursion
and verifies equality with the stock prefixN enumeration. It proves
nonnegative accumulation, concatenation of successive subwindows
with shifted index, and summation of pointwise two-sided errors.
ClockPacketWindow binds a selected native mode read to the existing
OmegaCellTreeN orbit: for a supported initial packet within its proved
finite cone, every allowed probe path has the same local value whether
computed on the completed Ω response carrier or by the finite path
lattice. The complete time-window sum is exactly equal, and each
positive reference read is nonnegative. This is a **fixed reference
mode probe**, not yet the full compressed Fourier operator on an
arbitrary interacting packet.

CarriedClockPair is a further finite construction on the same actual
Ω energy carrier, not just a numerical pair of clocks. Two distinct
existing cell addresses carry two comparison coordinates of a single
state. At each TreeN-indexed round, two prescribed unit turns act on
the disjoint coordinate frames. The proof uses the actual native gate
pairing preservation and the off-address fixed-read theorem. Both
coordinates evolve continuously without reset, the whole energy
pairing is preserved, and their relative phase is exactly the ordered
product of per-round relative turns times the initial comparison
energy. The common-preparation theorem allows equal initial reads.
It does not identify the turns with a locally generated collision
Hamiltonian; the gate sequence is specified. Existence and selection
of independent phase channels, dynamically coupled to the same
collision and not just externally driven gates, remain open.

## Analytic disturbance bound (not a Lean theorem about collision)

Let U be the same fixed unitary collision step as in additive.md and let
0≤A≤I be the positive compressed time read. For normalized ψ define
U_±(ε)=exp(∓iεA)U and K_n=Σ_{t=1}^n U^{-t} A U^t. Let P be orthogonal
projection away from ψ, σ=||P K_n ψ||. The relative branch in the
interaction picture is a product of n unitary exponentials with
generators of norm ≤1. Its derivative at zero is ∓i K_n ψ; its second
derivative has norm at most n² uniformly on the real ε-axis, by
differentiating the product twice. Taylor with integral remainder yields
    U^{-n} U_±(ε)^n ψ = ψ ∓ iε K_n ψ + R_±
    ||R_±|| ≤ n² ε²/2.
If the comparison channels are discarded, the equal mixture of the
two branch states is ρ_n. Its loss of fidelity to the unperturbed
state is L=1-<U^n ψ,ρ_n U^n ψ>. Exactly
    sqrt(L)=||(P U^{-n}U_+^nψ,P U^{-n}U_-^nψ)|| / sqrt(2).
The reverse triangle inequality in this direct sum gives
    |sqrt(L)-|ε|σ| ≤ n² ε²/2.
Thus the measured mean is not the disturbance: the leading
disturbance amplitude is controlled by the variance of accumulated
Heisenberg reads. The read of additive.md, -Im< U_-^nψ,U_+^nψ >/(2ε),
has error at most 2n³ ε²/3 from Σ expectations: take three derivatives
of the overlap (norm ≤(2n)^3), use its odd imaginary part and its
derivative at zero. If all A_t share ψ as eigenvector, their
exponentials change its phase only and L=0 exactly. σ=0 alone removes
the leading term, not necessarily the full disturbance.
The stock StateReduction.p3dl_state_variance is the native abstract
variance identity on an Ω algebraic vector state. CarriedClockPair
proves the scalar two-weight spectral specialization:
V=w v (a-b)² for w+v=1. Strictly positive weights and separated
rates force nonzero variance. E.g. a=b=1/2 and a=1/4,b=3/4 with
equal weights have the same mean but variances 0 and 1/16.
The finite native carried pair justifies neither the exact exponential
coupling nor a general identification of this variance with the
collision duration. The floating noncommuting two-dimensional
controls test the analytic inequalities on a separate model; no
raw packet trajectory from additive.md has been reconstructed.

## Remaining physical question

Positive additive reading removes sign cancellation from direction
change, but vector contrast, total phase, elapsed proper time and
actual internal synchronization are distinct. The finite clocks
are calibrated against explicitly chosen free reference data.
No unique preparation-independent physical time, intrinsic choice of
comparison generator, or bandwidth/separation bound for the actual
interacting state follows from the scalar results alone. Finite phase
copies do not prove an autonomous clock memory or measurement event.
