# Which data survive an Ω refinement?

Analytical deductions at `2361ca5bdaed15169aca0bb09370219620d48826`. Paths are relative to the repository root. G-numbers here refer to `Interfaces/LocalGlobalBridge/Rootless_Global/`. The Hilbert comparisons below use ordinary completeness and the concrete complex edge realization. The [native draft](RefinementOrderDraft.lean) checks the finite transfer at the original and expanded anchors, equality of first readings and orthogonality of successive details. The gluing and operator-limit arguments are analytical.

## 1. Three directed operations

* **Depth within one alphabet.** G392, lines 90–125, gives the cylinder lift and its left inverse. In the native list convention the new symbol is prepended. Thus $(Lf)(c::w)=f(w)$ and $(Mg)(w)=q^{-1}\sum_c g(c::w)$. The level weights are $q^{-n}$, so $M=L^*$ and $ML=I$. G403, lines 21–80, and G405, lines 8–32, identify this lift with zero new Haar detail and prove preservation of the pairing. For a fine multiplication observable $D_g$, compression gives $L^*D_gL=D_{Mg}$. Intertwining $D_g L=L D_f$ is stronger and holds exactly when $g=Lf$, by testing on the constant one. Thus indicators preserved this way are unions of complete child fibres. For a real $g$ the lost second moment $M(g^2)-(Mg)^2$ is the child variance. For example, a single child gives $1/q-1/q^2$ on its parent.
* **Arity at fixed root.** G520, lines 67–134, assumes a child embedding preserving indices. The lifted potential stays equal, energy equals the balanced energy, and round trip returns the balance projection. This preserves a balanced preparation. G711, lines 38–57, gives different uniform one-child masses for distinct arities. The first $q$ letters repeated to depth $n$ inside the $r$-alphabet, $q<r$, have mass $(q/r)^n$. The potential transfer does not identify those probability laws.
* **Inclusion on a common energy space.** G537, lines 10–59, orders anchors $a\le d$ by arity and admitted reach of the old root from the new root. Every pair has an upper bound. With $P_a$ the sector projection and $W_a=P_a W$, G552, G555 and G556 give $P_aP_d=P_dP_a=P_a$ for $a\le d$. G568 intertwines changes of pin with the response. A child cone at fixed arity is a smaller subspace, even though its word is longer. The inclusion arrow and the operation of prepending a symbol have different types.

The order matters for dynamics. Projections of the same arity commute and each pair of their reflections has square identity by `PHASE_III/Phase3_0102/FixedArityDynamics.lean`, lines 8–39. Nested projections commute even across arities. An adjacent rotating R249 pair consists of **incomparable** anchors that fit together into a larger one. Simply advancing through a chain of inclusions cannot generate this pair by using only projections of that chain.

## 2. Preparation and observation tests

Use `PHASE_III/Phase3_0130/ArityCofinality.lean`, lines 54–119. The increasing anchors $a_n=\mathrm{p3dotOut}(n)$ are cofinal and the residual energy tends to zero on every vector. Thus $P_{a_n}\to I$ strongly, also in the complex realization by splitting real and imaginary parts. These stages need not have finite dimension.

**Preparations.** Vectors $x_a\in W_a$ with $P_a x_d=x_a$ for $a\le d$ come from exactly one $x\in W$ by $x_a=P_a x$ if and only if $\sup_a\|x_a\|<\infty$. Indeed

$$
\|x_d-x_a\|^2=\|x_d\|^2-\|x_a\|^2 .
$$

Along the cofinal chain the right side gives a Cauchy criterion by monotone convergence of the squared norms. The limit has all the required projections, which separate vectors. Constructively one needs tail control to extract a name from this argument. Orthogonality of successive increments is already native in `PHASE_III/Phase3_0109/NestedIncrement.lean`, lines 16–39.

Along any inclusion the new preparation is the old vector plus an orthogonal detail. Equality of norms forces that detail to vanish. A family of exact projections with unit norm at **every** anchor is impossible. Distinct sibling subspaces are orthogonal and have a common upper bound. A unit vector there cannot project with norm one onto both. The same trace argument excludes normalized density matrices at every corner related by compression. One can retain subnormalized restrictions and normalize conditionally when the weight is nonzero. This is different from restricting a state to a subalgebra with the same unit.

**Observables.** Uniformly bounded operators $A_a\in B(W_a)$ satisfying $P_a A_d|_{W_a}=A_a$ for $a\le d$ are in bijection with $A\in B(W)$ by compression. For vectors in the directed union compute the matrix coefficient in any common upper stage. Compatibility makes it independent of the choice and the uniform bound extends the form from the dense union. The Hilbert representation of the form gives the unique operator. Positivity and the interval $0\le A\le I$ are detected on the same union. This criterion alone does not force membership in the smaller CL-23 response algebra.

For unit $x\in W_a$, $\langle x,A_d x\rangle$ is independent of every later stage. For a projected general preparation $x_a=P_a x$ it need not be constant. The error against the full reading is at most $2\|A\|\|x\|\|(I-P_a)x\|$ by expanding the two terms. Repeated observations require another test.

## 3. The refinement budget of an actual two-outcome read

Fix a projection $Q$, a unit $w\in W_a$ and set $p=\langle w,Qw\rangle$, $E_d=P_d Q|_{W_d}$ for $d\ge a$. Then $\langle w,E_d w\rangle=p$ and

$$
p(1-p)=\underbrace{\|(I-P_d)Qw\|^2}_{\langle w,(E_d-E_d^2)w\rangle}
       +\underbrace{\|(E_d-pI)w\|^2}_{\text{variance of the compressed operator}} .
$$

This is the orthogonal decomposition of $(Q-pI)w$. From $d$ to $f\ge d$ the first term decreases by exactly $\|(P_f-P_d)Qw\|^2$, which the second gains. The sum is the variance of a binary read with the indicated weights. This identity concerns operator moments independently of any choice of measurement instrument.

Use the actual base $P_a$, adjacent deep $Q$ and unit $w=\mathrm{r249Eta}$ of `PHASE_III/Phase3_0101/AnglePersistence.lean`, lines 49–72. At arity $q$ we have $P_aQw=\lambda w$, $\lambda=(q-1)/q^3$. Initially the two terms are $(h^2,0)$ where

$$
h=\sqrt{\lambda(1-\lambda)}=\|[P_a,Q]w\|=\mathrm{chord}/4 .
$$

The last equality uses `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean`, lines 12–58. Raise the enclosing root arity to $q+1$ without changing $w$ or the two cuts. The new anchor contains both since the deeper root is one admitted step away. Now $P_dQ=Q$ and the terms are exactly $(0,h^2)$. At $q=2$ this transfers $7/64$, with weights $1/8$ and $7/8$ unchanged. For example the compressed second moment changes from $1/64$ to $1/8$.

This construction recovers the clock scale as the positive square root of the initial compression defect. Refinement restores sharpness of the operator within the larger space. It does not choose a value of the projection. The reverse order of the commutator changes the sign but keeps this budget. A first-event rule needs evidence beyond these even quantities. Increasing the arity of **both cuts afresh** and changing $w$ would compare different experiments.

## 4. Exact preservation of all products is too strong

For an operator $T$ put $T_a=P_a T|_{W_a}$. The equality $(T^*T)_a=T_a^*T_a$ holds precisely if $(I-P_a)TP_a=0$, since the discrepancy is the square of this leakage in the sense $L^*L$. Requiring the equality also for $T^*$ means $[T,P_a]=0$. Hence a self-adjoint observable preserving its second moment at every anchor must be scalar. In particular a compatible family of projections at every anchor can only be all zero or all identity. Indeed its glued self-adjoint operator satisfies $\|Tx\|^2=\langle x,Tx\rangle$ on the union by taking larger compressions to the strong limit. Thus $T^2=T$ and there is no leakage at any stage.

Likewise a compatible family of unitary clocks at every anchor for each fixed time glues to a contraction with unitary compressions. Contractivity forces the image of each old vector to stay entirely in its old subspace, also for the adjoint. The clock is a scalar phase and its observable conjugation is trivial. For the scalar conclusion see `PHASE_III/Phase3_0100/GlobalCommutant.lean`, lines 67–146, for the real-linear native statement and `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeComplex.lean`, lines 149–158, for the complex operator statement. Even allowing a point-norm continuous one-parameter automorphism group to permute the countable set of sector projections cannot help. Each orbit is a connected countable metric space, hence a singleton by continuity of distance to the initial point.

On **the specific cofinal chain** of §2 the answer is different. The successive differences $P_{a_{n+1}}-P_{a_n}$ and initial $P_{a_0}$ give an orthogonal resolution of identity. Each difference is nonzero by the threshold mode at spine level zero in `PHASE_III/Phase3_0150/ArityPersistence.lean`, lines 39–60. Assigning arbitrary nonnegative frequencies to these summands gives strongly continuous unitary groups with nonnegative generators by orthogonal summation. They preserve every space along that chain. Preservation of the whole response algebra does not follow. Cofinality suffices to reconstruct vectors but substituting the chain for all intertwining tests changes the answer.

**Asymptotic version.** If $T_n$ are uniformly bounded and $\|[T_n,P_a]\|\to0$ for every fixed anchor, this holds for every element of the represented CL-23 algebra by polynomial approximation. For a fixed unit vector $u$, put $c_n=\langle u,T_nu\rangle$, with inner product linear in the second variable. Since every rank-one operator lies in that algebra by `Bridge/CompactIdeal/OmegaCompactClosure.lean`, lines 18–33, under the same Mathlib bridge root,

$$
(T_n-c_nI)x=[T_n,|x\rangle\langle u|]u\longrightarrow0
$$

for every fixed $x$. For unitaries, $|c_n|\to1$ and conjugation tends to the identity in norm on each fixed observable. No uniformity on moving probes follows. A nontrivial common time therefore needs a specified transport of the probes, weaker compatibility, or a changing observable family. Requiring all native anchors to be preserved as reducing subspaces excludes the dynamics being sought.
