# Arbitrarily many simultaneous completions from a bounded drive

**Scope.** This is a counterexample for the proposed self-recontact law on the larger class of local dose histories with nonnegative increments at most one in normalized units. It is an analytic construction with an exact rational test. It uses a prescribed input train, a fresh element per tick and sufficient stored readiness energy. Attainability by the specific rotating preparation or by the two-arm transport is open.

**Claim.** For any finite \(g=KP\ge1\), \(\kappa>1\), integer \(N\ge1\) and \(\epsilon>0\), a cumulative dose \(W\) bounded by \(1+\epsilon\) can cause \(N\) previously partial elements to complete together on a silent tick. Hence there is no uniform bound on the excess of total lamp mass over dose in this input class, even with both gains fixed.

## Construction

Set \(f(h)=h(2-h)\) and let the old lamp map on \([0,1]\) be
\[
 F(l)=1-(1-l)\max(0,1-\kappa l)^2 .
\]
Below saturation,
\[
 F'(l)=(1-\kappa l)^2+2\kappa(1-l)(1-\kappa l)\ge0,
 \qquad F'(0)=1+2\kappa .
\]
At and above \(1/\kappa\) the derivative is zero. Choose
\[
 0<h_1< \frac{\min(\epsilon,1,1/\kappa)}{4N(1+2\kappa)^N},
 \qquad l_j=f(h_j),\qquad
 h_{j+1}=h_j+(1-h_j)\kappa l_j.
\]
The displayed smallness is sufficient. Indeed \(l_j\le2h_j\) and \(h_{j+1}\le(1+2\kappa)h_j\) imply inductively \(0<h_j<1/2\), \(\kappa l_j<1\) and \(N l_N<\min(1,\epsilon)\) through \(j=N\). These values increase strictly. The identity
\[
 1-h_{j+1}=(1-h_j)(1-\kappa l_j)
\]
gives \(l_{j+1}=F(l_j)\).

Start in darkness at dose zero. Prime with \(W_0=1/2\), then prescribe, with \(l_0=0\),
\[
 W_j=1+(j-1)l_{j-1}+h_j/g,\qquad 1\le j\le N.
\]
The first increment after priming is \(1/2+h_1/g<1\). Later increments are positive by monotonicity and smaller than one since \(1<W_j<1+N l_N\). At step \(j\) the old mass is \((j-1)l_{j-1}\), so the fresh control is exactly \(h_j\). The \(j-1\) active older cells simultaneously grow to \(l_j\). Induction gives exactly \(j\) equal positive lamps after this step.

Hold \(W=W_N\) fixed. Since \(N l_N>(N-1)l_{N-1}+h_N/g\), every subsequent fresh control is negative. The older lamps grow together. While \(0<l<1/\kappa\), one has \(F(l)\ge f(\kappa l)\ge\kappa l\). Thus they reach the saturation range in finitely many ticks and all become one on the next step. Their energy comes from the \(N\) separate ready elements. Equal total lamp weights impose no equality on the underlying age amplitudes.

## Rational witness

Run `python3 recontact_burst.py`. With \(g=\kappa=2\), \(N=5\) and \(h_1=2^{-18}\), the program checks the inequalities directly in rational arithmetic and replays all cells individually. The total dose stays below 1.01. Five lamps first reach one at tick 10, with the priming tick numbered zero. Only the displayed doses are rounded. This witness has strict saturation comparisons and strictly positive or negative fresh excesses. Continuity over the finite run preserves the completion count under sufficiently small admissible perturbations of the doses.
