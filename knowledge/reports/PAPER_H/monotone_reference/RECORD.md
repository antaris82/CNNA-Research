# A finite-time exact autonomous latch is obstructed by the bounded generator

Work on the same actual completed real Ω edge carrier after the analytical construction of its skew generator K=S-S*, ||K||<=2, U(t)=exp(tK). No new dynamics. A fixed real orthogonal projector P represents a proposed protected region; Q=I-P. These are analytical results on the already conditional group (not Lean-checked). Earlier finite-word alignment and CL-281 are distinct, discrete statements.

## 1. Entry into permanently protected subspace

Bounded K implies that t -> Q U(t)x is real analytic (the entire complexified series converges on every compact complex disk). If Q U(t)x=0 for all t in a nonempty interval, all scalar matrix elements vanish identically by analytic uniqueness. Therefore Q U(t)x=0 for every real t, including before entry. In particular:

* If a single state becomes exactly resident in a fixed region for a whole subsequent interval, it was already resident there for its entire trajectory.
* If Ran P is invariant even only under U(t) for t>=0 (inherent to an exactly protected register), analyticity applied to every x in Ran P implies invariance for negative t as well. Hence Ran P is reducing, P commutes with U(t), and no energy can enter it from its complement.
* The same argument for any fixed bounded self-adjoint A uses the analytic scalar B(x,e^(-tK) A e^(tK)x). If expectation becomes exactly constant on an interval, it was constant for all time. This does not exclude approaching a plateau only in the limit, intermittent reads, nonfixed regions, or different autonomous evolutions with unbounded generators.

These strengthen the earlier fixed-region dispersal result: even a proposed new stationary protected subspace not subject to that particular dispersal proof cannot be both an exact permanent store and a destination of new information under this bounded time-independent global generator. The conclusion concerns exact residency/constant expectation, not the general existence of QFT events. Compare CL-153 for a discrete finite-span plateau obstruction; it has different assumptions.

## 2. Approximate protection versus speed of filling the same register

For unit x_t=U(t)x let r(t)=||P x_t||^2 and c=||Q K P||=||P K Q|| (adjoint skewness). The derivative is

    r'(t) = 2 B(P x_t, P K Q x_t),
    |r'(t)| <= 2 c sqrt(r(t)(1-r(t))).

The own-sector contribution vanishes by skewness; the norm inequality uses orthogonal energy splitting. For eps>0 differentiate arcsin sqrt((r+eps)/(1+2 eps)): absolute derivative <= c, since its denominator is 2 sqrt((r+eps)(1+eps-r)). Integrate and let eps decrease to zero. This avoids excluding times where r equals 0 or 1.

    |arcsin sqrt(r(t))-arcsin sqrt(r(s))| <= c |t-s|.

Thus filling an initially empty proposed record to energy r_* > 0 requires at least arcsin(sqrt(r_*))/c of the group parameter, if c>0. Perfect protection c=0 implies no filling. A small outward coupling of the entire region implies a correspondingly small maximal write rate. This is a coupling-norm condition, not a deduction from small leakage of just one state. It is sharp in the supplied two-dimensional rotation comparison: P projects onto the second axis, K=c times the planar skew matrix, x initial first axis, r=sin^2(ct) up to the first full transfer. The latter is not stable; later transfer reverses. For the actual bound c<=2, filling to r_* takes no less than arcsin(sqrt(r_*))/2. No claim that this bound is attained by actual Ω turns.

## 3. What the obstruction excludes and does not exclude

A predetermined change of P or K can allow switching or isolate a store after writing, but that moves the explanation to the switch and violates the fixed autonomous bounded-generator hypotheses. An internal linear register that changes the apparent local Hamiltonian is still subject to the statement if the total closed generator is bounded and the global record projection fixed. Genuine asymptotic registration, coarse graining, an unbounded total generator, nonunitary dynamics, or an evolving effective region are not excluded by this theorem. They are separate obligations, not inferred exceptions. An exact continuous spectrum does not guarantee causal relativistic dynamics or unique individual outcomes.

The positive contraction M in [MONOTONE](MONOTONE.md) provides the explicit counter-control: strictly monotone order from 0 to 1 ASYMPTOTICALLY under precisely the same U, without a sharp projection or finite-time exact latch. This shows why merely observing a persistent monotone collective read cannot establish an orthogonal protected event. The next step is to derive actual response feedback realizing a stable approximate record with a known coupling/retention tradeoff, and to demonstrate whether the response itself changes the effective accessible region without an externally issued schedule.
