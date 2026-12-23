# Finite-window proof map

Dot’s DotWindowCounting provides uniqueness and monotonicity of markings, the offset inequality and the endpoint count argument. The following modules apply these facts to the captured ideal train with ordinary protected storage, empty initial tapes, price \(P\), \(K\ge0\), \(KP\ge1\). Corrected endpoint \(k\) occurs at \(t_i(k)=4k+a_i\).

1. **SampledBands** defines a source condition. Each \(B\)-block segment starting at \(k\) in the target interval must contain an endpoint \(j\) with
   \[
     W_A(j)=d+l+v,\quad l\in\mathbb N,\quad v\ge\delta,\quad 2KPv<1
   \]
   for each \(0\le d\le W_A(k)\). Here \(W_i=Y_i/P\) at corrected endpoints.
2. **TerminalMarks** reconstructs bounded histories from just two terminal marking witnesses. Each new lamp is classified by equality to one or strict inequality. Real equality in general remains undecided.
3. **CapturedGrowth** derives the dose identities from reception, delay and protected stock. After startup, \(1\le2K(Y_i-PM_i)\) and \(Y_i-PM_i\le P\). Write \(M_i=C_i+b_i\) for full count and accumulated partial weight. Tracking gives \(0\le b_A(k)\le W_A(k)\). Inserting this offset into the sampled band forces \(b_A(k+B)\ge b_A(k)+\delta\).
4. **FiniteEmpty** takes \(1\le n\), \(n+Bh\le m\) in a train of \(m\) blocks, with markings through \(t_i(n+Bh)\). If \(h\delta\ge2\), combined partial mass grows by at least two. The initial residual sum is at most \(2P\), the final sum strictly positive, and input grows by \(PBh\). Hence fewer than \(Bh\) full releases occur. Finite comparison gives a common block where every newly exposed cell in both arms has lamp weight strictly below one. Double-negated source coverage suffices to exclude the contrary count branch. Partial releases remain possible.

## Rotor lemmas

**StrictFirst** combines rational first coordinates with exclusion of positive exact returns. **SmallReturn** splits finite lists into overlapping strips using cotransitivity. For \(r=e/4,\ nr>2\), two of \((n+1)^2+1\) different indices share a box of width \(2r\). Rotation by the earlier inverse gives a constructive positive return within \(e\) of identity.

**HalfGrid** uses \(W_A(k)\le k/2+1\) and \(2\delta\le1\). Overlapping intervals yield \(d+2\delta\le m'/2\le d+3\delta+1/2\) with \(m'\le k+4\). Advancing by pairs moves the same residue modulo one into \([k,k+4]\).

## Robust comparison without marking witnesses

**RobustTick** derives station-mass monotonicity from nonnegative fresh lamp energy and protected roll invariance. Write \(x,y\) for the starting and ending mass of one corrected block. Every fresh lamp in it satisfies \(\ell+x\le y\) for every sufficient finite supply. Cotransitivity with \(y+\varepsilon<y+2\varepsilon\) and test point \(x+1\) gives either \(\ell<1-\varepsilon\) throughout the arm, or \(x+1\le y+2\varepsilon\).

**RobustRun** iterates this comparison over \(J\) blocks. Either some common block satisfies the strict lamp bound in both arms, or there exist integers \(A+B=J\) with mass gains at least \(A-2J\varepsilon\) and \(B-2J\varepsilon\). These integers allocate lower bounds. They need no decision of exact saturation and carry no event-count interpretation.
