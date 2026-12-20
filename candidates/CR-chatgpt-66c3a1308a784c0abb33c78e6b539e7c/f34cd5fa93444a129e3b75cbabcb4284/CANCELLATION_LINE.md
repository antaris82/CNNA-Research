# Two outgoing channels, including the preparation with zero stationary projection

> **Open analytical extension, CR-chatgpt-6dd24a86f5254392a427ef7aa10f17b7.** This earlier ChatGPT working note is supplied for scrutiny of the global model. The candidate covers only the finite and algebraic results listed in [the report](REPORT.md). The numerical rerun in spectral.log tests selected identities. It cannot certify the spectral or scattering limit.


Exploratory analytical continuation of [BINARY_SPECTRUM.md](BINARY_SPECTRUM.md), sections 1–5. This document uses the same fixed binary view, the complete ternary response tails and the same autonomous additive skew comparison below observation center a. It assumes its companion's Hilbert space realization and spectral reduction. No Lean certificate or independent review of these infinite-dimensional claims is asserted.

## 1. Statement

Let f_i=f_(a.i) and x=b_0 f_0+b_1 f_1, with arbitrary complex b=(b_0,b_1) of norm one. The f_i are orthonormal. Write P_i for the whole outgoing cone below a.i, and P_stat for the kernel projection. Calling the total operators J_full and D_full to distinguish them from child 0, the rescaled generator J_full=(32/5)K and s=5t/32 give the same flow exp(sJ_full)=exp(tK). Below D_full=−iJ_full, so that exp(sJ_full)=exp(isD_full). Denote by I the union of the two open intervals y_1<ω²<y_2 in this rescaled frequency variable, as determined in BINARY_SPECTRUM.

Let p(z)=2z²+r(z), using the descendant resolvent contribution r of that document. For real ω in I use the **lower** half-plane boundary value p=p(ω−i0), appropriate to the positive sign in exp(isD_full). It satisfies

    p³−(ω²+30)p²+24ω²p+18ω⁴=0,
    ρ(ω)=Im(ω/p)/π > 0.

For ω>0 choose the unique root with negative imaginary part. The negative-frequency value is its conjugate at −ω. Define the transfer matrix

    A(ω) = p/(p²−30p−9ω²) [ p−6       −12+3iω ]
                             [−12−3iω    p−24    ].

For each branch one obtains an actual limit

    lim_(t→+∞) ‖P_i exp(tK)x‖²
       = ‖P_i P_stat x‖² + ∫_I ρ(ω) |(A(ω)b)_i|² dω.             (1)

The first term is given in BINARY_SPECTRUM (7). The integral is strictly positive in both branches for every normalized preparation, including b proportional to (2,−1). Compactness of the unit sphere in this two-dimensional preparation space gives a strictly positive uniform lower bound for each integral. This is a result about the whole-cone energy observable of one specified evolution. Distinguishing mutually exclusive detector records in a different observable algebra would require a separate argument.

## 2. Orthogonal internal spaces of the two children

Use E and H from BINARY_SPECTRUM. The initial x lives in the orthogonal sum of their ranges. Decompose that invariant space as the top two-dimensional span of e_a,H_a and two mutually orthogonal child spaces V_i. Each V_i consists of the E and H columns at all centers at or below a.i. Every vector of V_i lies in P_i. The converse inclusion is unnecessary. In particular P_i e_a need not be zero.

The sum of all J_v at or below a.i restricts on V_i to an exact copy J_i of the rooted generator, because the column expansion for f_v uses descendants only. Extend it by zero on the other summands. Let D_i=−iJ_i on V_i. The remaining term J_a has range in span(e_a,f_0,f_1). If X(s)=exp(isD_full)x and y_i(s) is its orthogonal projection to V_i, the coupled equations are

    y_i'(s) = iD_i y_i(s) + f_i d_i(s),
    d_i(s) = ⟨f_i,J_a X(s)⟩,
    y_i(0) = b_i f_i.                                          (2)

The inner product is linear in its second argument. No factorization of independent initial reservoirs is assumed. The child sources d_i(s) are determined by the complete state. They vanish on stationary input by BINARY_SPECTRUM (2). In particular the stationary component contributes no constant forcing term.

## 3. Source decay and strong asymptotic comparison

We detail the convergence argument. The scalar resolvents tested on the three vectors e_a,f_0,f_1 have upper and lower boundary branches which are smooth inside either open band. At a band end their continuous densities vanish at least as the square root of the distance from that end. The following finite reduction verifies the needed regularity.

For the coordinate map X used in BINARY_SPECTRUM section 5, X* sends e_a and f_i to coordinate basis vectors in the first and second blocks, respectively. Their resolvents are obtained from the inverse block matrix in that section. The lower block is zP(z)^(-1). For the first coordinate e_a the off-diagonal factors involve only Lδ_a, supported on the two children, and the explicit term 1/z. Thus it suffices to check P(z)^(-1) through the first child level. Eliminate all lower levels, using the mean and difference basis on the first pair. The resulting three by three matrix has root diagonal b=2z², root coupling −h=−√2 z² to the mean and child block N(z)+rI, with N from BINARY_SPECTRUM. Its determinant is

    det(N+rI) · (b+r).

Indeed r det(N+rI)=−h²(N_TT+r). The determinant det(N+rI) cannot vanish at real z≠0, since then N_TT+r=0 and the determinant would equal −(81+9z²). Also b+r cannot vanish there, by the nonzero constant 18z⁴ in the cubic for p. These statements cover every band endpoint and interior point. Thus none of the relevant resolvent entries has a pole there.

At each positive or negative endpoint the discriminant of the cubic has a simple zero. A triple root would give a multiple zero, so a simple root separates analytically and the remaining quadratic yields a convergent expansion in the square root of the local frequency difference. The upper and lower branches meet at a real value. The jump of the resolvent therefore vanishes at least as the square root, with the first two derivatives bounded by constants times distance to powers −1/2 and −3/2. For off-diagonal complex entries one uses the jump of the upper and lower boundary values, or polarization of the diagonal measures. The companion's absence of nonzero atoms leaves only the stationary atom at zero. Its contribution to (2) vanishes.

It follows that each d_i(s) is O((1+s)^(-3/2)) for s≥0. Indeed its spectral density is a linear combination of the entries just described. On a closed band integrate its Fourier integral by parts once, using the zero endpoint values. Bound the integral of the derivative within distance 1/s of either endpoint by O(s^(-1/2)). On the remaining interval integrate by parts once more. The derivative boundary terms and the integral of the second derivative after division by s are also O(s^(-1/2)). Restoring the first factor 1/s gives the asserted estimate. Both sources are consequently integrable and square integrable.

Variation of constants in (2) now gives a norm-convergent integral on V_i,

    η_i=b_i f_i + ∫_0^∞ exp(−iuD_i) f_i d_i(u) du,
    ‖y_i(s)−exp(isD_i)η_i‖ ≤ ∫_s^∞ |d_i(u)| du = O(s^(-1/2)).

This establishes the outgoing comparison directly. The weak limit of exp(isD_i)η_i equals its stationary projection by the companion spectral result. The same weak limit is the V_i component of P_stat x, since y_i is the V_i component of X(s). The top two-dimensional component converges in norm to its stationary value. Subtracting these stationary terms gives

    X(s) = P_stat x + ∑_(i=0,1) exp(isD_i) η_i^mov + o(1)

in norm, with η_i^mov the projection of η_i off ker D_i. The two moving summands have disjoint cone supports and vanish weakly. Cross terms against the fixed P_i P_stat x vanish in the limit even when the top basis vectors have cone tails. It remains to evaluate ‖η_i^mov‖².

## 4. Scalar spectral density and the transfer matrix

The spectral measure of f_i for its own D_i has root resolvent z/(2z²+r(z)), by the lower block inverse on the child copy and the coordinate identity for f_i. Consequently its continuous density on I is ρ above. This density is strictly positive by the nonreal branch argument in BINARY_SPECTRUM. The density is the same in both children. Any atom at zero is omitted when computing the moving part.

For Im z<0 put

    a_i(z)=b_i+∫_0^∞ exp(−izu) d_i(u) du.

The source estimate justifies continuous boundary values on the real axis. The spectral theorem in the norm-convergent formula for η_i gives

    ‖η_i^mov‖²=∫_I ρ(ω)|a_i(ω)|² dω.                           (3)

To compute a, apply the same decaying exponential transform to the projected Duhamel formula for ⟨f_i,y_i(s)⟩. The transform of exp(isD) is (z−D)^(-1)/i. The scalar convolution becomes a product. After canceling the common factor 1/i, this gives

    ⟨f_i,(z−D_full)^(-1)x⟩ = [z/p(z)] a_i(z).

The full two-child resolvent on the left is computed from the same three by three reduced matrix in section 3. Eliminating the top diagonal b subtracts h²/b=z² from the mean entry. In the mean and difference basis the inverse to use is therefore

    z [ p−3       −9+3iz  ]^(-1)
      [−9−3iz      p−27   ].

Conjugate this inverse by the orthogonal matrix with rows (1,1)/√2 and (1,−1)/√2, and divide by z/p. This yields exactly a(z)=A(z)b, with the letter b here denoting the preparation column. Taking the lower boundary values proves (1).

## 5. Strict positivity, including the cancellation line

Suppose an integral in (1) vanished. The density is positive on the open bands, and every entry of A is continuous there. The corresponding numerator must vanish on the entire positive open band. For i=0 this would read

    (p−6)b_0+(−12+3iω)b_1=0,

and for i=1 the analogous equation is

    (−12−3iω)b_0+(p−24)b_1=0.

If b_i=0 the other coefficient is immediately forced to vanish. Otherwise p would be affine in ω on an interval, say p=u+vω. Substitution into the cubic gives a polynomial identity. The coefficient of ω⁴ requires v²=18. The coefficient of ω³ then requires u=21. The constant term u²(u−30) contradicts this. Hence each outgoing integral is positive. The corresponding two Hermitian quadratic forms on the input bank are positive definite. The lower bound is uniform over normalized inputs, since both forms are continuous on a compact unit sphere.

The nonzero stationary term in (6) of the companion happens to disappear on b_0+2b_1=0. The calculation here shows why this cancellation cannot empty a whole output cone at late times. It eliminates the stationary component while both continuous outgoing contributions remain.

## 6. Numerical consistency check

The estimates below use ordinary floating-point quadrature over the positive band plus complex conjugation for the negative band. They are illustrative comparisons of the analytical formulas. The bounds and strict positivity above do not rely on these decimal values.

| Preparation (normalized) | Root-row limiting mass | Cone 0 limiting mass | Cone 1 limiting mass |
|---|---:|---:|---:|
| (1,1) | 0.07285999 | 0.24910212 | 0.67803789 |
| (1,−1) | 0.00809555 | 0.74685010 | 0.24505435 |
| (2,−1) | 0 | 0.81209623 | 0.18790377 |
| (1,0) | 0.01619111 | 0.68967766 | 0.29413123 |
| (0,1) | 0.06476444 | 0.30627456 | 0.62896100 |

The integrated moving quadratic forms had numerical minimum eigenvalues 0.06063779 and 0.18776250. Adding them and the stationary form 2(1,2)^t(1,2)/(7+2√19) reproduced the identity within 4.5×10^(-16) maximum absolute entrywise discrepancy in the performed calculation. This consistency check is not an interval certificate. The exact conclusion is strict positivity. These are comparison energy shares, and no outcome probabilities, unique detector events or physical time scale are inferred.
