# How far can equal local angles propagate?

This analytical test compares the **isolated** active angles of adjacent stars. The two frequencies of the coupled orbit in [JOINT](../transport/JOINT.md) are separate quantities. Use the actual integer arities $2\le q<m<l$ and [CLOCK](../transport/CLOCK.md). Put
$$
\rho_j=1-1/j,\qquad
\mu(q,m)=\frac{m-q}{q(m-1)}=1-\frac{\rho_q}{\rho_m}.
$$
The double-turn angle $4\arcsin\sqrt{\mu}$ increases strictly with $\mu$. Equal angles are therefore equivalent to
$$
\rho_m^2=\rho_q\rho_l,\qquad
ql(m-1)^2=m^2(q-1)(l-1).
$$
This criterion makes no reference to the preparation-dependent amplitudes.

## The terminal pair

Set $d=m-q$. Expansion gives
$$
l=\frac{(q-1)m^2}{q(q-1)-d^2}.
$$
The denominator must be positive, so $m\le 2q-1$. This bound is attained for every $q$, with $l=(2q-1)^2$ and $\mu(q,m)=\mu(m,l)=1/(2q)$. This is the unique maximizer of the common angle at fixed $q$ because $\mu(q,m)$ increases strictly in $m$. In particular the only balanced triple at $q=2$ is $(2,3,9)$. The known [three-turn resonances](../selection/PERIOD.md) occur at $\mu=1/4$. The larger maximizers have equal angles but lose this specific resonance. Balance alone need not select a triple. Both $(9,15,50)$ and $(9,17,289)$ satisfy it.

Since $m^2$ and $(m-1)^2$ are coprime, the equality forces
$$
k=\frac{ql}{m^2}=\frac{q(q-1)}{q(q-1)-d^2}\in\mathbb N,\qquad k>1.
$$
Hence $d^2\ge q(q-1)/2\ge q^2/4$ and $l/m=k m/q\ge3$. For **every** $n>l$,
$$
\mu(l,n)<\frac1l<\frac{1}{l-1}\le\frac{\mu(m,l)}2.
$$
No four increasing finite integer arities have three consecutive equal local angles. Even the supremum of the next compression parameter lies strictly below half the previous one. The factor one half compares $\mu$, not angles. This obstruction uses the integer middle arities. It only rules out this particular calibration law.

## What survives under refinement?

For the maximal balanced triples the [general scale formula](SCALE.md) yields
$$
\theta_+\sim 4/\sqrt q,\qquad
\theta_-\sim 2\sqrt2/q,\qquad
\operatorname{Var}(a)\to1/8
$$
for the specified first-crest window. Consecutive views $(q,q+1,q+2)$ also approach $1/8$ but run on different scales. Exact balance and maximization are additional criteria. They neither follow from ordering the labels alone nor produce a rule for iterating a common clock through the entire tree.
