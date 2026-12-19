# The proposed intrinsic threshold is not yet a physical switch

This tests the time-independent energy criterion of [REGIONAL §5](../regional_access/REGIONAL.md) against the exact same-carrier orthogonal-record budget of CL-281. The positive fixed effect of [MONOTONE](MONOTONE.md) provides a second threshold comparison. No switch or record mechanism is assumed to exist.

## 1. No sharp deterministic finite-energy decision on arbitrarily close inputs

Let a,b be orthogonal unit vectors with P a=a and P b=0 in a nontrivial actual sector and complement. Such choices are available by harmonic row contrasts and edges outside the selected cone. For any interior energy threshold gamma in (0,1), and 0<delta<min(gamma,1-gamma), form the two unit states

    x_+ = sqrt(gamma+delta) a + sqrt(1-gamma-delta) b,
    x_- = sqrt(gamma-delta) a + sqrt(1-gamma+delta) b.

These are deliberately chosen test vectors across the decision boundary, not a physical preparation rule. The regional read is gamma+delta and gamma-delta, respectively, and their full-carrier squared separation is exactly

    D(delta) =
      (sqrt(gamma+delta)-sqrt(gamma-delta))^2
      + (sqrt(1-gamma+delta)-sqrt(1-gamma-delta))^2.

Rationalize both differences to see D(delta) -> 0 as delta -> 0, with D(delta)/delta^2 -> 1/[gamma(1-gamma)].

If one common native isometric writer T were to select the two different decision labels into orthogonal record components z_+, z_- in some fixed actual record sector R, then CL-281 yields

    ||z_+||^2 + ||z_-||^2 <= D(delta).

Hence a nonzero uniform record-energy lower bound eta for both labels is impossible at an arbitrarily fine threshold. Even demanding merely small normalized overlap |B(z_+,z_-)| <= kappa ||z_+|| ||z_-|| for kappa<1 gives

    2 eta (1-kappa) <= ||z_+-z_-||^2 <= D(delta),

using twice the product of the norms <= their squared sum. For nonorthogonal labels this is still a quantitative margin constraint. The conclusion also applies to the threshold of the monotone effect F_x(t): for an individual continuous orbit states just before and after the crossing can be arbitrarily close, so no common fixed isometry can record a hard temporal threshold into uniformly energetic orthogonal labels. This concerns the full input preparation including any purported apparatus. Encoding different labels in the supplied apparatus already is not a derived decision.

In contrast the exact linear split x -> (Px,(I-P)x) preserves energy and continuously encodes both amplitudes, not a hard decision. No selection of a unique branch follows and no additional Hilbert factor is asserted. A physically realized approximate controller would need a transition interval, vanishing record strength at the threshold, nonorthogonality, or a mechanism outside the hypotheses. Choice of a transition width is not yet derived.

## 2. A smooth stop-rule comparison has an exact limitation too

To test rather than postulate feedback, suppose one ADDS the state-dependent skew flow

    dX/ds = g(<X,M X>) K X,

where M is the fixed monotone contraction of MONOTONE and g is a nonnegative Lipschitz scalar on [0,1]. This is a hypothetical nonlinear comparison, not native dynamics and not a derivation of the new parameter s. It preserves energy by skewness. For X(0)=x of unit norm, reparameterize the original orbit by solving

    tau'(s)=g(F_x(tau(s))),   tau(0)=0,
    X(s)=U(tau(s))x.

The formula verifies the differential equation, and local Lipschitz uniqueness of its vector field on bounded sets gives the same solution. The scalar vector field is globally Lipschitz since F is 1/pi-Lipschitz. Thus this feedback only changes the rate on the existing orbit, not its geometry or a lost gap C_d whose value was zero on the whole orbit.

Choose a threshold theta>F_x(0) with g(theta)=0 and g(r)>0 for F_x(0)<=r<theta. Since F_x is strictly increasing with range (0,1), there is a unique finite tau_* with F_x(tau_*)=theta. The scalar flow below it cannot reach tau_* at a finite s: uniqueness at the equilibrium (also backwards) already implies this. Quantitatively if L is a Lipschitz constant of g, then tau'<= (L/pi)(tau_*-tau) and the remaining separation is at least tau_* exp(-Ls/pi), for nonnegative s. The orbit approaches tau_* asymptotically (if the limit were smaller, its strictly positive scalar speed would contradict bounded convergence). This gives a clean counterexample to identifying a smooth autonomous slowing with an exact irreversible tick: the proposed stop is asymptotic, and the same continuous orbit never acquires an absent gap.

This result does NOT show that every autonomous state-dependent coupling is a time reparameterization: it holds only for scalar modulation of the existing K, not for feedback that changes its direction or couples independent response subspaces. Neither g nor a new clock variable is derived by this comparison. The next viable step is to construct a *noncommuting* response-derived coupling whose reciprocal action changes the missing mode, while tracking all the energy and distinguishability costs rather than selecting a classical threshold branch.
