# Reversible Steps and Regional Memory

*Dynamics and continuum comparisons on a rootless tree*  
CNNA · Paper D2 · R2 · 29 December 2026  
Jan Seeck (editor)

[LaTeX](CNNA_Paper_D2_R2_EN.tex) · [Review notes](REVIEW_R2.md) · [Lean sources](D2) · [Declaration index](declarations.tsv)

**Abstract.** How much of a reversible evolution can a region predict? For a product of two response reflections, two successive reads at one defining projection determine every later read there. For one adjacent child, even the present read and the total energy together fail to determine the next observed energy at any positive stride. Summing over the admitted children gives exactly two exceptional width pairs with a closed sampled read, at multiples of three. A reversible outlet has a critical observation scale $N\asymp q^2$. At that scale we minimize the inlet energy per unit initial bank energy for a prescribed relative phase at fixed length. Separately, rational wave steps on the Haar spectrum converge strongly in a specified representation under time refinement, although the operator norm of the doubling defect remains two.

## 1 · Where does the missing term go?

Let $P$ be a regional orthogonal projection and $R$ a reversible linear step. Inserting $P+(\mathrm{I}-P)$ between the steps and using additivity gives

$$
PR^2P-(PRP)^2=PR(\mathrm{I}-P)RP .\tag{1.1}
$$

For the binary–ternary pair of Paper A the two reads on the visible line have coefficients $1/8$ and $9/16$. Their difference $-7/16$ returns through the complement. The intervening projection changes what the last read can see. Section 20 explains why linearity matters.

**Lean** · [Difference and memory](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0001/Reduction.lean#L83-L102)

As $q\to\infty$ with $N_q/q^2\to\tau$, the emitted fraction tends to $1-e^{-16\tau}$. At positive finite $\tau$, holding the bank length fixed and steering through a relative phase $\theta$ costs at least $4\tau+\theta^2/(16\tau)$ in the limit, measured in units of $|z_0|^2>0$. Sections 9 and 12 give the bounds and the attaining controls.

### Three questions about one step

When can a rate be transported without a phase error? Sections 2–5 compare wave and heat evolution. Which projected data determine a future? Sections 6–8 test this at a cut. What does an observation window retain? Sections 9–20 follow energy through a store, an outgoing history and a sequence of cells.

 **Evidence.** N marks results in the native project. C marks a Mathlib comparison. P marks a proof here with new Lean source awaiting host checks. Section 21 and the appendices give assumptions, editions and a guide to the terminology.

## 2 · From contrasts to a wave

Fix a finite width $q\ge2$ inside the countably branching tree $\Omega$. The choice of a sector and a pin does not impose a global root. At each word of length $n$, $q$ child values have a mean and $q-1$ independent contrasts. Paper D1 counts

$$
m_n=(q-1)q^n,\qquad \alpha_n=(q-1)q^n,\qquad
 (q-1)\sum_{n<N}m_n\alpha_n^{-2}=\sum_{n<N}q^{-n}.\tag{2.1}
$$

The number of independent contrasts before level $N$ is $q^N-1$. If $\alpha_n\le x<\alpha_{n+1}$, including the constant yields $C(x)=q^{n+1}$ and $x<(q-1)C(x)\le qx$. This follows from $\alpha_{n+1}=q\alpha_n$.

**Lean** · [X1 · N · Successive rates](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0105/ShiftLapse.lean#L9-L13) · [A1 · N · Dimension](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G690HaarSpectralCounting.lean#L26-L35) · [X1 · N · Counting interval](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G698HaarCriticalCounting.lean#L24-L30)

The integers in (2.1) play different roles. One counts dimensions, the other is an energy rate. The native wave core indexes a nonempty coefficient by $c::w$ with rate $\alpha_{|w|}$. The empty word has rate zero and its two entries are fixed. Counting all child labels as independent contrasts would count a redundant mean.

**Lean** · [A1 · N · Counted trace](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G690HaarSpectralCounting.lean#L100-L104) · [A1 · N · Word rate](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G449FiniteHaarEnergyOperator.lean#L10-L12) · [H3 · N · Empty word](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0097/CoreIteration.lean#L37-L46)

### A reversible step on a positive mode

Write $(x,p)$ for position and momentum. The core stores $(p,x)$. On the finite core the skew generator squares to minus the spectral operator on each component, modulo potential equivalence. We choose its Cayley step. For rational $\alpha>0$ and $k\in\mathbb{Q}$ set

$$
 s=k^2\alpha,\quad A=\frac{1-s}{1+s},\quad B=\frac{2k}{1+s},\qquad
 M_k(\alpha)=\begin{pmatrix}A&B\\-\alpha B&A\end{pmatrix}.
$$

**Proposition 1 · N, fixed parameter**

The map preserves $p^2+\alpha x^2$ and $xp'-x'p$ on two inputs. Its inverse is $M_{-k}$. On the named product completion $U_k(0)=\mathrm{I}$, $U_k(m+n)=U_k(m)U_k(n)$ and $U_{-k}(1)U_k(1)=\mathrm{I}$.

*Proof.* 
The identity $A^2+\alpha B^2=1$ gives the energy equality by expansion and gives determinant one. Replacing $k$ by $-k$ changes just the off-diagonal signs. Iterate on each coefficient, fixing the empty word separately. The completed statement uses the representative map on the weighted and form-norm completions, with $q>0,\ q-1\ge0,\ q\ge1,\ q-1\ge1$ in the native field. Its read on classes is the class of the iterated representative. The finite identities therefore descend. In detail the Dirac energy augmented by the squared constant position satisfies $E_{\rm aug}\le E_{\rm prod}\le2E_{\rm aug}$ for the product norm. This controls the constant coordinate lost by weighting positions by the rate alone.

**Lean** · [X4 · N · Product bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0098/CoreProductForm.lean#L50-L74) · [W1 · N · Generator](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0092/WaveCore.lean#L30-L40) · [W1 · N · Energy](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0092/WaveCore.lean#L97-L105) · [W1 · N · Area](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0092/WaveCore.lean#L107-L117) · [W1 · N · Composition](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0100/CompletedGroup.lean#L87-L101) · [W1 · N · Inverse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0100/CompletedGroup.lean#L103-L115)

### What information survives a depth mask?

At fixed $k$ each depth energy is invariant. With positive total Dirac energy and both components vanishing above $N$, the depth shares through $N$ are nonnegative and sum to one. Equal masked pairs remain equal after iteration, since each mode uses only its own pair. Every function of these shares, including their finite Shannon entropy, is constant. The last inference is analytical.

**Lean** · [H3 · N · Shares](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0098/ResolutionInformation.lean#L24-L28) · [H3 · N · Normalization](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0098/ResolutionInformation.lean#L88-L93) · [H3 · N · Mask](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0098/ResolutionInformation.lean#L37-L56)

## 3 · What fixes a phase?

### A stationary path need not minimize

For an edge of a discrete path use $L(x,y)=(y-x)^2-s(x+y)^2$. On a step $(x,p)\mapsto(y,p')$, variations $e,f$ give

$$
 \delta L=2[(y-x)(f-e)-s(x+y)(e+f)]=4k(p'f-pe).
$$

Thus the interior variations of a two-step orbit cancel. At $k=1,\alpha=2$ the path $0,d,0$ costs $-2d^2$, below the zero path for $d\ne0$. The normalized action in the Lean counterexample is $L/(4k)$, so the strict comparison has the same direction at this $k$.

**Lean** · [W2 · N · Boundary term](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0098/WaveVariation.lean#L87-L97) · [W2 · N · Stationarity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0098/WaveVariation.lean#L99-L107) · [W2 · N · Counterexample](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0099/ActionContinuant.lean#L115-L123)

### Endpoint recovery

Set $F_0=0,\ F_1=1,\ F_{n+2}=2A F_{n+1}-F_n$. The determinant and trace of $M_k$ give this recurrence for $x_n$. The coefficient of initial momentum at endpoint $n$ is $B F_n$. For a unit planar multiplier with real part $A$, the imaginary part of its $n$-th power is its initial imaginary part times $F_n$. Equality of the recursions leaves the relation between the two systems to be established separately.

**Lean** · [W2 · N · Recurrence](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0099/ActionContinuant.lean#L25-L39) · [W2 · N · Endpoint](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0099/ActionContinuant.lean#L45-L67) · [W2 · N · Rotation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0102/AngleContinuant.lean#L33-L55)

**Proposition 2 · C, rational resonance**

For $k,\alpha\in\mathbb{Q},\ k\ne0,\ \alpha>0$, some positive endpoint loses the momentum coefficient exactly when $k^2\alpha\in\{1/3,1,3\}$. Otherwise each positive endpoint determines the initial momentum at fixed initial position, with no inverse bound uniform in the horizon.

*Proof.* 
Choose $0<\theta<\pi$ with $\cos\theta=A$. Then $F_n=\sin(n\theta)/\sin\theta$. A zero makes $e^{i\theta}$ a root of unity, so $2A$ is a rational algebraic integer and hence an integer. In the open interval $(-2,2)$ only $1,0,-1$ occur, giving the three displayed $s$ and first lost horizons $3,2,3$. Otherwise the pigeonhole principle applied to multiples of $\theta/\pi$ gives positive $n$ with $|\sin(n\theta)|$ arbitrarily small. Two initial momenta differing by one give the claim.

**Lean** · [W3 · C · Exact set](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/ContinuantResonance/ContinuantResonance.lean#L229-L238) · [W3 · C · Uniqueness](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/ContinuantResonance/ContinuantResonance.lean#L288-L296) · [W3 · C · Conditioning](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/ContinuantResonance/ContinuantResonance.lean#L315-L336)

### The same polynomial measures leakage

On a rational angle mode $U$ of the actual cuts, $PQP\,U=\lambda U$, $PU=U$, $0<\lambda<1$, use $A=2\lambda-1$ in the same recurrence. At time $n$ the energy outside $P$ is exactly

$$
 4\lambda(1-\lambda)F_n^2\,\lVert U\rVert ^2 .
$$

The two-step binary resonance $k=\alpha=1$ on the wave side gives $x_2=-x_0$, independently of $p_0$. On the reflection side a noninteger rational trace $2A$ and a nonzero such mode exclude a period for the full map.

**Lean** · [X4 · N · Leakage](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0102/AngleContinuant.lean#L72-L104) · [X4 · N · Resonance](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0099/ActionContinuant.lean#L69-L80) · [X4 · N · Period test](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_II/RESEARCH_R250_PERIOD_CLASSIFICATION/R250_PeriodArithmetic.lean#L29-L49)

### Two meanings of a step

The integer $n$ counts iterations of a fixed map. The rational parameter $k$ selects the map. A time interpretation requires a relation between them. The next comparison supplies one explicitly.

## 4 · Transport and time refinement

In the marked binary–ternary–binary chart take three duplicate-free lists of sizes $2,3,2$, with the first two marked children in their respective lists. On the two shell planes the transport has coordinate matrix $J_*= \frac23\left(\begin{smallmatrix}1&-1\\1&1\end{smallmatrix}\right)$. It preserves the native pairing between these planes. Its Euclidean matrix satisfies $J_*^\top J_*=\frac89\mathrm{I}$, so omitting the chart metrics gives a different energy.

**Theorem 3 · N, matched steps**

Let the rates be $r^2,s^2$ for rational $r,s$, with $s\ne0$. Use source coordinates $(p,rx)$ and choose the target $(x',p')$ by $(p',sx')=J_*(p,rx)$. Let $V$ be the transported source step minus the stepped target, both embedded in the target plane. For $u=kr,\ v=\ell s$ and initial embedded energy $E_0$,

$$
(1+u^2)(1+v^2)\mathcal{E}(V)=4(u-v)^2E_0 .\tag{4.1}
$$

If $E_0\ne0$, the two outputs agree exactly when $kr=\ell s$.

*Proof.* 
In the stated coordinates the multiplier is $z(u)=(1-u^2+2iu)/(1+u^2)$. The transport commutes with complex multiplication in these coordinates. Its pairing identity leaves $|z(u)-z(v)|^2 E_0$, giving (4.1). For zero embedded input the difference vanishes for every pair of parameters.

**Lean** · [T1 · N · Pairing](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0095/ShellWaveTransport.lean#L56-L60) · [T1 · N · Coordinates](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0095/WaveChartBridge.lean#L52-L53) · [T1 · N · Defect](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0096/TransportDefect.lean#L13-L26) · [T1 · N · Equivalence](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0095/WaveChartBridge.lean#L83-L93)

### A strong limit with a maximal doubling defect

Subtracting $M_k^2$ from $M_{2k}$ gives the relative squared energy defect

$$
 f(h)=\frac{16h^3}{(1+4h)(1+h)^2},\qquad h=k^2\alpha .
$$

This follows by squaring the diagonal difference and adding $\alpha$ times the squared upper-right difference. It tends to $4$ as $h\to\infty$. On the full comparison space $\ell^2$ indexed by words the defect therefore has norm $2$ for every $k\ne0$, by testing single deep words and using the triangle inequality.

**Lean** · [T2 · N · Rational identity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0093/WaveClosedDifference.lean#L84-L136) · [T3 · C · Operator norm](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/ActualModes.lean#L148-L162)

In the comparison chart $\sqrt\alpha x+ip$ the phase is conjugated. For $m=2^j$, $k=t/(2m)$, $\omega=\sqrt\alpha$, the scalar error from $e^{-it\omega}$ is at most $|t\omega|^3/(12m^2)$. First truncate a fixed vector, then bound the remaining error by twice its tail norm. This proves strong convergence. The comparison transports the completed iterates for rational $t$ by a map weighting nonempty words by the square root of cylinder mass and treating the root separately. The norm calculation concerns the full diagonal space.

**Lean** · [T3 · C · Chart](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/ActualModes.lean#L96-L100) · [T3 · C · Bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/Dyadic.lean#L69-L76) · [T3 · C · Completion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/ActualCompletion.lean#L121-L129) · [T3 · C · Phase](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/TimeRefinement/IdentifiedFlow.lean#L62-L64)

### Two sources of error

For a finite family write $f_i=M_\ell(\alpha_i)^n z_i,\ g_i=M_k(\alpha_i)^m z_i$, and let $K$ be the retained indices. With modal energy $E_i$ and weights $w_i$,

$$
 \sum_i w_i E_i(f_i-\mathbf{1}_{i\in K}g_i)
 =\sum_{i\notin K}w_i E_i(z_i)+\sum_{i\in K}w_i E_i(f_i-g_i).
$$

Separate the two sets and apply energy conservation on the discarded set. Refining the step cannot by itself remove the first term.

**Lean** · [X4 · N · Finite identity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0096/WaveFiniteBudget.lean#L41-L66) · [X4 · N · Core conservation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0097/CoreIteration.lean#L55-L64)

## 5 · A dissipative evolution on the same rates

On the uniform boundary of a fixed $q$-sector, let $E_n$ average on cylinders of length $n$, and put $D_n=E_{n+1}-E_n$. The orthogonal details have rates $\alpha_n$ of (2.1). The projection $E_0$ keeps constants. The choice of an evolution still matters.

### From implicit steps to heat

On finite cylinder data take the multiplier $b_n=(1+t\alpha_n)^{-1}$, $t\ge0$ rational. Applied to $f+t\Lambda f$ it returns $f$ modulo the finite potential equivalence. The multipliers commute. In the actual cylinder order the step preserves nonnegativity and constants. To see the order mechanism, for $f=E_N f,\ N>0$, sum by parts to get

$$
 E_0f+\sum_{n<N}b_nD_nf
 =(1-b_0)E_0f+\sum_{0\le n<N-1}(b_n-b_{n+1})E_{n+1}f+b_{N-1}f .
$$

Each weight is nonnegative and their sum is one. At height zero the map is the identity.

**Lean** · [X1 · N · Commutation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G721HaarImplicitDynamics.lean#L61-L65) · [H1 · N · Inverse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G721HaarImplicitDynamics.lean#L49-L59) · [H1 · N · Order](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0207/CylinderImplicitOrder.lean#L209-L216) · [H1 · N · Constants](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0207/CylinderImplicitOrder.lean#L218-L225)

**Proposition 4 · C, the uniform sector**

On real $L^2$ of the uniform sector the operators

$$
 H_t f=E_0f+\sum_{n\ge0}e^{-t\alpha_n}D_nf,\qquad t\ge0,
$$

form a strongly continuous, positive contraction semigroup preserving constants. The right derivative at zero exists precisely on the operator domain of $\Lambda$ and equals $-\Lambda f$.

*Proof.* 
Use the same finite convex combination, then density and closedness of the positive cone. Multiplication on details gives the semigroup law. For continuity use a finite truncation and contractivity. The difference quotients on the details are bounded by $\alpha_n$ in absolute multiplier. Thus $\sum_n\alpha_n^2\lVert D_nf\rVert ^2<\infty$ suffices. Conversely, projecting a derivative onto every detail gives exactly this summability by orthogonality.

For $q=2$ the constructed witness has $\lVert D_nf\rVert ^2=4^{-n}$. Its form energy is finite, whereas each term of the operator test equals one.

**Lean** · [H2 · C · Details](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SectorHeat/SectorHeat.lean#L108-L146) · [H2 · C · Positivity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SectorHeat/SectorHeat.lean#L62-L77) · [H2 · C · Converse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SectorHeat/SectorHeatGenerator.lean#L141-L162) · [H2 · C · Witness](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SectorHeat/SectorBinaryWitness.lean#L145-L159)

### An information bound with a different hypothesis

Let $i$ enumerate the counted contrasts, with rates $\alpha_i$ repeated according to $m_n$. For $0\le p_i\le1$ and $M_2=\sum_i p_i\alpha_i^2<\infty$, the comparison gives, for $L>0$,

$$
 0\le\sum_{\alpha_i>L}-p_i\log p_i\le\frac{2M_2}{L}+\frac{q}{(q-1)^2L^2}.
$$

Indeed $-p\log p\le4p\log\alpha+\alpha^{-4}/e\le2p\alpha+\alpha^{-4}$ for $\alpha\ge1$. Sum using (2.1) and $0\log0=0$. No normalization is required. The finite share invariance of Section 2 supplies no such infinite moment bound.

**Lean** · [H3 · C · Trace](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SpectralEntropy/CountedRateEntropy.lean#L22-L38) · [H3 · C · Entropy tail](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/SpectralEntropy/CountedRateEntropy.lean#L40-L55)

## 6 · When is a regional state sufficient?

Let $\HH_p$ be the completed real energy space at a pin $p$. Write $P_a$ for the orthogonal response projection obtained by minimizing energy again at the data of region $a$. On nested anchors $a\le d$, $P_aP_d=P_a$. The projections retain the influence of the exterior through the chosen extension.

### Three extension tests

A step $U$ descends to one region exactly when

$$
P_ax=P_ay\quad\Longrightarrow\quad P_aUx=P_aUy .\tag{6.1}
$$

Necessity follows by applying a local rule. Sufficiency follows by taking $y=P_ax$, so the canonical next read on the image is $z\mapsto P_aUz$. No linearity is needed. If local steps $L,M$ represent strides $i,j$ at $a\le d$, then at a common tick $mi=nj$,

$$
 P_a M^n(P_dx)= L^m(P_ax).
$$

This follows by iterating the two identities on the same full trajectory.

For the staged rules $S_a$, supply a monotone cofinal sequence $a_n$. For each input name $X$ for $x$, supply names $Y_{X,n}$ for $S_{a_n}(P_{a_n}x)$ and a modulus $\mu_X$. The squared distance of the represented outputs is at most $2^{-k}$ whenever $n,m\ge\mu_X(k)$. Given this track, the equations

$$
 P_a S_d(P_dx)= S_a(P_ax)\qquad(a\le d)
$$

are necessary and sufficient for a unique realizing map. The case $a=d$ places each output in the range of its cut. The track gives the limit and the cofinal reads separate points.

**Lean** · [Input names and modulus](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L47-L52)

**Lean** · [R1 · N · One region](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L109-L117) · [R1 · N · Alignment](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L177-L185) · [R1 · N · Coherence](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L88-L93) · [R1 · N · Uniqueness](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L38-L41)

There is a second route. Give full output names on a source family covering every finite gradient packet, with a specified choice of source index for each packet. A nonexpanding extension exists exactly when every pair of sources satisfies the squared-distance bound for its outputs. The bound makes images of approximants Cauchy. Density gives uniqueness among sequentially continuous extensions. For the packet iteration in this construction the initial approximation bound persists uniformly over finite times.

**Lean** · [R1 · N · Full outputs](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0218/CL216CompletionDynamics.lean#L280-L314) · [R1 · N · Iteration bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0218/CL216CompletionDynamics.lean#L260-L264)

**Theorem 5 · N, two reads**

Let $P,Q$ be two response projections, $R=(2P-\mathrm{I})(2Q-\mathrm{I})$ and $r_j=PR^jx$. Then $r_{j+2}=2PRr_{j+1}-r_j$. Hence two successive reads determine every subsequent read.

*Proof.* 
Writing $J=2P-\mathrm{I}$, we have $R^{-1}=JRJ$ and $PJ=P$. Thus $P(R+R^{-1})=2PRP$. Apply this to $R^{j+1}x$ and iterate.

A rule preserving the pairing at *every* region is far more constrained. The native rigidity theorem gives one common sign on the full carrier. If each member of such a family is a square of another member, all members are the identity. Preservation of the total energy alone leaves the examples below available.

**Lean** · [R2 · N · Recurrence](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L227-L239) · [R2 · N · Future](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217ReadHistory.lean#L33-L40) · [R2 · N · Encodings](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0199/GenesisFoilFutureQuotient.lean#L49-L62) · [R2 · N · Rigidity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L116-L135) · [R2 · N · Squares](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L333-L337)

## 7 · One child or the whole admitted star

Start at width $q=b+2\ge2$ with the pin at the base vertex and $P$ its response projection. A finer child cut has width $r>q$. In both experiments write $R=(2P-\mathrm{I})(2Q-\mathrm{I})$. We ask when $PR^n x$ can be computed from $Px$ alone, for *every* input and fixed $n>0$.

**Theorem 6 · N, stride classification**

For a single admitted child at $r=q+1$ there is no such stride. Even the pair $(Px,\lVert x\rVert ^2)$ with $Px\ne0$ fails to determine $\lVert PR^nx\rVert ^2$. For the sum of the finer cuts over all $q$ admitted children, a local rule exists precisely when

$$
 (q,r)\in\{(2,3),(3,9)\}\qquad\text{and}\qquad 3\mid n .
$$

*Proof.* 
For one child the response plane of Paper A has compression $\lambda=(q-1)/q^3$. On it $R$ has real part $c=2\lambda-1$ and transverse coefficient $s$ with $s^2=1-c^2$. Since $0<\lambda\le1/8$, the rational $2c$ lies strictly between $-2$ and $-1$. The root-of-unity test of Section 3 excludes both zero sine and zero cosine at every positive multiple of the angle. Inputs $(1,\pm1)$ have the same visible component and energy. Their next visible squares differ by a nonzero signed product of four times the two coefficients of the power.

For the star, $Q=\sum_{i<q}P_{pi,r}$ is self-adjoint and idempotent by the distinct branch ranges. On the visible child contrasts the native compression is $PQP=gP$, where

$$
 g=\frac{r-q}{q(r-1)},\qquad 0<g<\frac12.
$$

Thus the recurrence on that part has coefficient $2(2g-1)$. A return of the hidden direction forces this rational number to be an integer strictly between $-2$ and $0$, hence $-1$. Solving $4g=1$ gives $(4-q)r=3q$ and just the displayed pairs. With coefficient $-1$, the recurrence gives $r_3=r_0$ and period three. The full sampling identity $PR^n x=PR^n(Px)$ on the admitted strides extends the calculation to arbitrary inputs. On a nontrivial contrast plane the two other residues retain a hidden term.

**Lean** · [R3 · N · One child](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217ExactStride.lean#L162-L169) · [R3 · N · Equal energy](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217EqualEnergy.lean#L150-L165) · [R4 · N · Star](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0220/CL218StarCompression.lean#L170-L181) · [R4 · N · Classification](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219AdmittedStarClassification.lean#L37-L43) · [R4 · N · Canonical rule](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219AdmittedStarClassification.lean#L56-L61)

### The binary calibration

For a single path of length one, D1, Section 9, gives $\lambda_1=(r-q)(1-q^{-2})/[(q+1)(r-1)]=(1-1/q)g$. The gains differ even for the same pair of widths.

**Lean** · [A2 · N · Path angle](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249C_PathProjectors.lean#L194-L208) · [R4 · N · Star compression](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0220/CL218StarCompression.lean#L170-L181)

With the orientation in Paper A, at $q=2$ one has $(c,s)=(-3/4,\sqrt7/4)$. Two ticks give $(a,\beta)=(2c^2-1,2cs)=(1/8,-3\sqrt7/8)$. On the plane the return operator in (1.1) is $-s^2P$ for single ticks and $-\beta^2P$ for double ticks. It kills the hidden direction. Paper E uses the same rotation arithmetic in its calibration. In E the angle parameter $\varphi=\arccos(3/4)$ is acute. The oriented matrix has argument $\pi-\varphi$. The trace called $\beta$ in D1's three-dose formula is $2a=1/4$. Our $\beta$ denotes the signed sine. A record requires a further construction.

**Lean** · [A2 · N · Adjacent gain](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/C109Clock.lean#L473-L484) · [A2 · N · Cosine](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L205-L211) · [A2 · N · Sine](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L227-L248) · [R3 · N · Return](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104TwoTick.lean#L256-L271)

### Control case at fixed width

At a common width the anchor projections commute. So do sums, scalar multiples and products within that family. Any history of their reflections preserves each of those projected energies and maps each corresponding range into itself.

**Lean** · [X5 · N · Equal widths](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0102/FixedArityDynamics.lean#L36-L39) · [X5 · N · Algebra](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0102/FixedArityDynamics.lean#L62-L80) · [X5 · N · Energies](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0102/FixedArityDynamics.lean#L82-L87)

## 8 · A reversible outlet with a prepared history

Keep the double-tick coefficients $a,\beta$. Choose a lateral site and a third child distinct from its inlet and outlet. The construction provides orthogonal unit directions $U$ in the bank, $V_j$ on the outgoing ladder and $W_j$ on the incoming ladder, $j\ge0$. The site and the parameter $b=q-2$ of the rotation are separate data. The word $T$ on the completion preserves the pairing and has an explicit two-sided inverse.

$$
\begin{aligned}
 W_{j+1}&\mapsto W_j \ (j\ge0), &W_0&\mapsto V_0, &V_j&\mapsto V_{j+1} \quad(j\ge1),\\
U&\mapsto aU+\beta V_1, &V_0&\mapsto -\beta U+aV_1.
\end{aligned}
$$

In particular $TU=aU+\beta V_1$, $TV_0=-\beta U+aV_1$, $TW_0=V_0$. The two half-ladders shift in opposite age directions. This arrangement allows the entire word to be inverted.

**Lean** · [O1 · N · Site](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L845-L856) · [O1 · N · Pairing](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L203-L209) · [O1 · N · Inverse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L212-L221) · [O1 · N · Mixing](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L253-L259) · [O1 · N · Entry](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L271-L276)

**Proposition 7 · N, the prepared orbit**

With initial state $U$, the state, bank cut and energy outside that cut at time $N$ are

$$
T^NU=a^NU+\beta\sum_{j=1}^N a^{N-j}V_j,\qquad
 a^NU,\qquad 1-a^{2N}.\tag{8.1}
$$

*Proof.* 
The first identity follows by shifting each previously emitted term and adding the new one at age one. The cut kills the tail. Orthogonality and $a^2+\beta^2=1$ give its energy.

More generally, on inputs orthogonal to $U,V_0$ and every $W_j$, the cut stays equal to its initial value and the $U$-coordinate stays zero. The initial cut may be nonzero. Starting instead with $V_0$ produces an immediate bank component. Starting with $W_0$ delays that return by one tick.

**Lean** · [O1 · N · Orbit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L391-L412) · [O1 · N · Cut](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L458-L462) · [O1 · N · Energy](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L473-L485) · [O1 · N · Domain](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L429-L443) · [O1 · N · Incoming witness](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L536-L543)

### Reconstruction and approximation

Apply $T^{-1}$ to the bank equation and iterate. This gives

$$
 U=\beta\sum_{j=0}^{N-1}a^jT^{-(j+1)}V_1+a^NT^{-N}U,\qquad
 \lVert a^NT^{-N}U\rVert ^2\le(1+N\beta^2)^{-1}.
$$

Thus a diminishing bank read coexists with recoverability. Separately, no single finite expression made from sector projections, the identity, sums, scaling and composition equals $T$. A sequence of such expressions does converge strongly to $T$, also for each fixed power. The order of the quantifiers matters when the power increases with width.

**Lean** · [O2 · N · Reconstruction](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L742-L764) · [O2 · N · Rate](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104Outlet.lean#L932-L947) · [O3 · N · Obstruction](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CR19b74OutletNonfinite.lean#L29-L37) · [O3 · N · Stages](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0253/CR5901637bStrongProduct.lean#L92-L94) · [O3 · N · Powers](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0253/CR5901637bStrongProduct.lean#L237-L241)

## 9 · The observation window

Let $F_q(N)$ be the emitted energy of a unit bank in (8.1). The angle calculation in Section 7 gives the exact numbers

$$
\begin{aligned}
\lambda_q&=(q-1)/q^3,\qquad a_q=1-8\lambda_q(1-\lambda_q),\\
 \delta_q&=\beta_q^2=16\lambda_q(1-\lambda_q)(1-2\lambda_q)^2,\quad
 F_q(N)=1-(1-\delta_q)^N .
\end{aligned}\tag{9.1}
$$

Here $0<a_q<1$, $0<\delta_q<1$ and $q^2\delta_q\to16$. Hence for fixed width all the initial energy eventually leaves the bank, whereas a fixed number of ticks sees vanishing emission as the width increases. In symbols,

$$
 \lim_{q\to\infty}\lim_{N\to\infty}F_q(N)=1,\qquad
 \lim_{N\to\infty}\lim_{q\to\infty}F_q(N)=0 .
$$

The native short-window theorem covers $N_q/q^2\to0$. The native long-window test requires $N_q\ge 2^k q^2$ eventually for each $k$ and gives vanishing survival. At $N=q^2$ the native lower bound is $15/16$ for all sufficiently large widths.

**Lean** · [A2 · N · Amplitude](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL104TwoTick.lean#L79-L95) · [O4 · N · Scale](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L756-L774) · [O4 · N · Order](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L434-L437) · [O4 · N · Lower bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L387-L423) · [O4 · N · Tail](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L93-L110)

**Theorem 8 · P, simultaneous limit**

For integers $N_q\ge0$ with $N_q/q^2\to\tau\in[0,\infty)$,

$$
\lim_{q\to\infty}F_q(N_q)=1-e^{-16\tau}.\tag{9.2}
$$

At any finite width the absolute error relative to this limit is at most
$\lvert N_q\delta_q-16\tau\rvert+N_q\delta_q^2$.

*Proof.* 
For $d\in[0,1]$, $1-d\le e^{-d}\le(1+d)^{-1}\le1-d+d^2$. Two powers of order $N$ on this interval differ by at most $N$ times the base difference. Thus $0\le e^{-Nd}-(1-d)^N\le Nd^2$. The exponential on the negative half-line is 1-Lipschitz. Take $d=\delta_q$ and use $N_q\delta_q\to16\tau$, $\delta_q\to0$. This includes $N_q=0$. Appendix A gives the independent subdivision proof.

**Lean** · W8 · P · [Subdivision](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L85-L108) · [Error](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L188-L200) · [Limit](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Energy.lean#L90-L104) · [Outlet](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L102-L108)

### A different word admits a return

In the closed return construction, write $B,R,S$ for bank, record and second inlet slot. With $d=aB-\beta R$, the new reads are

$$
 R'=\beta B+aR,\qquad Y'=\beta d+aS,\qquad B'=ad-\beta S .
$$

The specific preparation with $(B,R)=(\beta,a)$ and vacant remaining slots has unit energy. Its first triple $(R',Y',B')$ is $(1,0,0)$, its second $(a,-\beta^2,-a\beta)$. The fresh output is dark once. Its energy on the next round satisfies $q^4(Y'')^2\to256$. This feedback word changes the routing assumed in (8.1).

**Lean** · [O5 · N · Equations](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeClosedReturn.lean#L66-L74) · [O5 · N · Two rounds](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeClosedReturn.lean#L168-L203) · [O5 · N · Scaled energy](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeClosedReturn.lean#L324-L339)

## 10 · A bank with two real components

To store a history on the same completed space, choose six distinct arms. Two hold the bank coordinates. Two incoming and two outgoing ladders carry pairs. The code constructs a site of width six. The independent adjacent width $q$ still selects the real coefficients $a,\beta$.

Write pairs as complex numbers to shorten the formulas, with $D(z)=|z|^2$. Multiplication is the planar product on two real coordinates. For a supplied unit pair $u$, one tick consumes the next inlet pair $w$, changes the bank $z$ and writes a new head $y$,

$$
z'=u(az-\beta w),\qquad y=\beta z+aw .\tag{10.1}
$$

The inlet loses its head and older records move back one slot. The inverse takes the stored head, undoes the turn by $\bar u$, then applies the transposed real rotation. The native six-arm word has both inverse identities on the completion. Reading its entire path gives this recursion even on inputs with a nonempty history.

**Lean** · [B1 · N · Site](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/SixArm.lean#L30-L56) · [B1 · N · Collision](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L67-L67) · [B1 · N · Reduction](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmBridge.lean#L125-L132) · [B1 · N · Inverse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmWordLedger.lean#L34-L42) · [B1 · N · Surjectivity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmWordLedger.lean#L44-L52)

### Which energy does a packet score count?

For $y=(y_1,y_2)$ put $s_\pm(y)=(y_1\pm y_2)^2/2$. The two scores sum to $D(y)$. Let $v_n(j)$ denote the stored pair of age $j$ after $n$ steps, with initial tape $v_0$ and inlet $w_j$.

**Theorem 9 · N, arbitrary initial history**

For every full state and every finite $n$,

$$
 D(z_n)+\sum_{j<n}\big[s_+(v_n(j))+s_-(v_n(j))\big]
 =D(z_0)+\sum_{j<n}D(w_j).
$$

The remaining stored pairs satisfy $v_n(n+j)=v_0(j)$.

*Proof.* 
Expansion of (10.1) gives $D(z')+D(y)=D(z)+D(w)$. Sum over the first $n$ collisions and use the shift of the stored ages. The old tape lies exactly beyond the prefix on the left.

**Lean** · [B1 · N · One tick](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L137-L139) · [B1 · N · Scores](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L225-L225) · [B1 · N · Prefix](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmWordLedger.lean#L88-L95) · [B2 · N · Old tape](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmStoredSynthesis.lean#L301-L317)

### When do prescribed streams represent one full state?

Two arbitrary finite streams, extended by zeros, can be realized together with a chosen bank value. For infinite streams the native condition on *each* stream is a family of names for its coordinate pairs and a Cauchy modulus for its prefix energies. These conditions are jointly necessary and sufficient. The two orthogonal preparations use separate moduli. Taking the two truncations at their respective bounds for $k+2$ yields squared-distance error at most $2^{-k}$.

This matters for Paper E. A tape and a sequence of nonnegative scores are now defined. A protected registration still depends on the receiver, thresholds and admissible preparation used there.

**Lean** · [B2 · N · Data](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/StreamSynthesis.lean#L27-L29) · [B2 · N · Finite synthesis](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmStoredSynthesis.lean#L206-L237) · [B2 · N · Equivalence](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmStoredSynthesis.lean#L191-L201) · [B2 · N · Error](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/SixArmStoredSynthesis.lean#L239-L268)

### A check on monitored histories

For an isometric history $H$, keep $K=PH$ and exit $L=(\mathrm{I}-P)H$. For any preceding response expression $C$ the two Gram operators of $KC,LC$ sum to $C^*C$. Iteration makes the surviving Gram operator plus all first-exit effects equal to the identity. This finite identity alone gives no infinite-time exhaustion.

**Lean** · [X5 · N · Gram identity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0103/MonitoredEffects.lean#L54-L66) · [X5 · N · Repeated monitoring](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0103/MonitoredEffects.lean#L82-L92)

## 11 · What does a prescribed turn cost?

Keep (10.1) and prescribe unit multipliers $v_j$ for $0\le j<N$. To force $z_{j+1}=v_jz_j$ choose

$$
 w_j=\frac{a-\bar u v_j}{\beta}\,z_j,\qquad D_N=\sum_{j<N}|u-v_j|^2 .
$$

Put zero after this inlet prefix and start with a blank tape. This is a finite preparation of Section 10. The condition $\beta\ne0$ follows from (9.1).

**Proposition 10 · N, exact preparation**

The inlet energy $C_q=\sum_{j<N}|w_j|^2$ satisfies

$$
\delta_q C_q=|z_0|^2\big[N(1-a_q)^2+a_qD_N\big].\tag{11.1}
$$

At each prescribed turn the new head has energy $|w_j|^2$. Over the next $k$ free steps after the prefix the two scores together receive $|z_0|^2F_q(k)$.

*Proof.* 
Substitution gives the prescribed bank trajectory, hence constant length. Expand $|a-\bar u v_j|^2=(1-a)^2+a|u-v_j|^2$ and sum. Apply the one-tick identity on the driven segment. On the free segment the bank loses a fraction $\delta_q$ of its remaining energy at each step.

**Lean** · [B3 · N · Trajectory](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldTurns.lean#L65-L82) · [B3 · N · Cost](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldBudget.lean#L32-L51) · [B3 · N · Actual inlet](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldRefinement.lean#L174-L182) · [B3 · N · Head](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldRefinement.lean#L184-L202) · [B3 · N · Release](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldRefinement.lean#L130-L145)

The native estimate uses $h_q^2=2(1-a_q)$. If $D_N\le h_q^2K$, $Nh_q^2\le T$, $K\ge0$, the full prepared energy is at most $(1+T+K)|z_0|^2$. Indeed $a_q h_q^2\le\delta_q$ and $(1-a_q)^2\le h_q^2\delta_q$.

**Lean** · [B3 · N · Chord](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldRefinement.lean#L23-L32) · [B3 · N · Total bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldRefinement.lean#L204-L212)

**Corollary 11 · P, cost at the emission scale**

Let $z_0\ne0$, $N_q/q^2\to\tau<\infty$, and allow the target turns to vary with $q$. The relative inlet cost stays bounded exactly when $q^2D_{N_q}$ stays bounded. If $q^2D_{N_q}\to L$, then

$$
 \frac{C_q}{|z_0|^2}\longrightarrow 4\tau+\frac{L}{16}.
$$

*Proof.* 
Set $T=N/q^2$, $S=q^2D_N$, $r=q^2(1-a_q)$, $d=q^2\delta_q=r(1+a_q)$. By (11.1), the relative cost is $B=(Tr^2+a_q S)/d$. We have $r\to8,\ d\to16,\ a_q\to1$. For every $q\ge2$, $2\le r\le8,\ 1\le d\le16,\ 1/8\le a_q\le1$. Hence $S/128\le B\le64T+S$. This proves both directions and the stated limit.

**Lean** · B11 · P · [Bounds](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Energy.lean#L129-L152) · [Equivalence](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Energy.lean#L154-L179) · [Limit](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Energy.lean#L181-L195) · [Bank bound](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L175-L182) · [Bank limit](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L151-L158)

For instance $v_j=u e^{i\omega/q^2}$ gives $L=\tau\omega^2$ by the small-angle limit. Even $v_j=u$ costs $4\tau$ in the limit because leakage continues. The target sequence was supplied. No autonomous choice of a turn, physical energy unit or duration in seconds follows.

## 12 · The least costly way to reach a phase

Suppose only the final direction relative to the free turn is specified. We retain the constant-length constraint at *every* intermediate time and all preparations of Section 11. For $N\ge1,\ z_0\ne0$ prescribe

$$
 z_N=u^Ne^{i\theta}z_0,\qquad -\pi\le\theta\le\pi .
$$

Winding is free. Every constant-length trajectory has unit multipliers $v_j=z_{j+1}/z_j$. Conversely, Section 11 realizes each such list.

**Theorem 12 · P, endpoint cost**

A constant relative turn $v_j=u e^{i\theta/N}$ attains the minimum. The relative input cost is

$$
C_{\min}(q,N,\theta)
 =\frac{N}{\delta_q}\left[(1-a_q)^2+4a_q\sin^2\!\left(\frac{\theta}{2N}\right)\right].\tag{12.1}
$$

For $N_q/q^2\to\tau\in(0,\infty)$ it tends to $4\tau+\theta^2/(16\tau)$.

*Proof.* 
Write $\bar u v_j=e^{i\phi_j}$, $|\phi_j|\le\pi$. Every winding gives $\sum|\phi_j|\ge|\theta|$. Trim the magnitudes to sum to $|\theta|$. This cannot increase the sum of $f(t)=2-2\cos t$ on $[0,\pi]$.

Put $m=|\theta|/N$. Unless all entries equal $m$, choose $x<m<y$. With $a=(x+y)/2$, $b=(y-x)/2$, replace the pair by $m,x+y-m$. The saving is

$$
 f(x)+f(y)-f(m)-f(x+y-m)
 =4\cos a\,[\cos(m-a)-\cos b]\ge0,
$$

since $a\le\pi/2$ and $|m-a|\le b$. Remove the fixed entry $m$ and repeat. The remaining mean stays $m$. Giving the equal steps the sign of $\theta$ realizes the bound. Apply (11.1). Now $N^2 f(m)\to\theta^2$ by Appendix A, so $q^2 N f(m)\to\theta^2/\tau$. Use Corollary 11.

**Lean** · B12 · P · [Pair](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Arc.lean#L75-L99) · [Minimum](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Endpoint.lean#L127-L144) · [Cost](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Endpoint.lean#L155-L163) · [Error](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Endpoint.lean#L165-L182) · [Limit](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Endpoint.lean#L184-L224)

**Lean** · [B3 · N · Admissible finite drive](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldTurns.lean#L65-L82) · [B3 · N · Identity used in the proof](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/HeldBudget.lean#L32-L51) · [O4 · N · Leakage scale](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeSamplingMoment.lean#L756-L774)

### A time scale with a specified objective

For $\theta\ne0$ the limiting cost is smallest at $\tau_*=|\theta|/8$ and its minimum is $|\theta|$, since

$$
 4\tau+\frac{\theta^2}{16\tau}-|\theta|
 =\left(2\sqrt{\tau}-\frac{|\theta|}{4\sqrt{\tau}}\right)^2 .
$$

At $\theta=0$ the infimum over positive $\tau$ is approached at zero. At $|\theta|=\pi,\ N=2$ the pair-averaging inequality can be an equality for unequal entries. Uniqueness is therefore deliberately excluded. This duration optimizes a control task relative to a supplied base turn. It gives no universal physical clock.

Numerical check for $\theta=1$ radian and $N=q^2/8$. The free window is a separate run.

| $q$ | $N$ | $q^2\delta_q$ | Free $F_q(N)$ | Driven $C_{\min}$ |
|–:|–:|–:|–:|–:|
| 4 | 2 | 9.393494 | 0.829508 | 0.971143 |
| 16 | 32 | 14.726948 | 0.849823 | 1.001273 |
| 128 | 2048 | 15.870194 | 0.862583 | 1.000029 |
| 4096 | 2097152 | 15.996089 | 0.864599 | 1.000000 |
| Limit | $\infty$ | 16 | $1-e^{-2}$ | 1 |

## 13 · Finite windows and a moving contact

Use a two-component profile $f_j$, $j\in\mathbb{Z}$, read from the completed space through the cell construction. Fix two unit planar multipliers $z,v$. In the first layer rotate locally by $z$. In the second, combine adjacent components and rotate by $v$. In coordinates the rule is

$$
 g_j=v\big((zf_{j-1})_1,(zf_j)_2\big),\qquad
 f'_j=\big((g_j)_1,(g_{j+1})_2\big).
$$

For $v=1$ the two components of the first layer move one cell in opposite directions. The choices of gates and the cell embedding belong to the construction.

**Theorem 13 · N, fixed local rule**

The finite words of radius $w$ converge on every input to a distance-preserving map with a two-sided inverse. This limit is unique among pointwise limits of those words. After $n$ steps its cell $j$ agrees exactly with the corresponding finite orbit whenever $|j|+n\le w$.

*Proof.* 
For a named input the tail bounds for the input and its first layer give a modulus for the squared-distance error of the word. Passing the forward and reversed layers to their limits gives the inverse identities. In the interior, one update at $j$ uses only $j-1,j,j+1$. Induction loses at most one cell of margin at each step. The same induction confines initially supported path data of radius $r$ to radius $r+n$.

**Lean** · [L1 · N · Layers](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/OmegaCellTreeN.lean#L184-L185) · [L1 · N · Input bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0268/CellGlobalOrbit.lean#L32-L41) · [L1 · N · Limit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0268/CellGlobalOrbit.lean#L101-L128) · [L1 · N · Exact interior](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0268/CellGlobalOrbit.lean#L61-L64) · [L1 · N · Support](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0268/CellGlobalOrbit.lean#L83-L99)

### Timing without an externally switched gate

A separate contact word uses a fixed finite contact list and the stride-three lattice. Write $f$ for its initial cell read. The strength at site $3j$ after $n$ steps is

$$
f_1\big(3(j-n)\big)\, f_2\big(3(j+n)\big)
 \qquad (|3j|+3n\le w).\tag{13.1}
$$

The control components propagate unchanged through intervening contacts. A zero product leaves the local hit map inactive. Preparing the two input components at the two indicated sites gives strength one at the desired event, zero at other valid times there, and zero at other valid sites at that time. The empty contact list and a singleton already yield different steps on a witness. Thus the product determines timing given a grid. It does not derive the grid.

**Lean** · [L2 · N · Product](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ContactTreeN.lean#L477-L482) · [L2 · N · Zero case](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/TagDependence.lean#L74-L79) · [L2 · N · Arrival](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ArrivalTiming.lean#L41-L46) · [L2 · N · Other times](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ArrivalTiming.lean#L55-L60) · [L2 · N · Grid](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ContactSelection.lean#L46-L53)

### Two boundaries of the construction

For two unit turns, partial [CL-297](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-297/e5f64d61404648d994c0350a9cda4fee/ProductOrbit.lean#L216-L222) preserves the pairing under iteration. For a fixed cell list [both inverse identities](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-297/e5f64d61404648d994c0350a9cda4fee/ProductInverse.lean#L69-L84) hold after applying `emit`. For a list selected from the input, the displayed inverse undoes that forward step. Packet equality is stronger.

In partial [CL-209](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordObstruction.lean#L29-L31), successive moving unit details have squared distance two. For every rational $\delta>0$, [one word](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L32-L43) works on the whole disk $x^2+y^2\le1$. The [generator bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingR249Generator.lean#L56-L59) assumes chart proximity and adds twice each of the perturbation and ideal bounds. A physical metric and clock remain open.

## 14 · Phase averages and resolved histories

### A sibling word with two different gains

Choose a duplicate-free list of $m$ children at width $q$. In the contrast case use weights summing to zero on that list. In the collective case use all ones. The respective compression numbers are

$$
 \lambda_{\mathrm c}=q^{-2},\qquad \lambda_{\mathrm s}=(q-m)q^{-3}.
$$

Here the cuts are those of the sibling word. The star of Section 7 has a different construction. For either mode let $V$ be its visible vector and $X$ the residual of the summed sibling cuts on $V$ after the base read. Supply $h$ with $h^2=\lambda(1-\lambda)$. In the chart $J(z)=h z_1 V+z_2 X$ the sibling reflections followed in the word by the base cut give

$$
 W^nJ(z)=J(u^nz),\qquad u=\varepsilon(1-2\lambda+2ih),\quad\varepsilon^2=1 .
$$

This follows from the compression identities and induction. The equation continues to make sense for a degenerate chart. It need not identify a two-dimensional subspace there.

**Lean** · [S1 · N · Word action](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL107Actual.lean#L93-L110) · [S1 · N · Common parity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL107Actual.lean#L112-L123)

For two such multipliers a common parity cancels from $u\bar v$. The cross term with a supplied real scale $d$ factors as

$$
 d\sum_{j<n}(u^jz)\overline{v^jw}
 =G_n z\bar w,\qquad G_n=d\sum_{j<n}(u\bar v)^j .
$$

Consequently the product of the two squared lengths minus the squared cross term is $|z|^2|w|^2(1-|G_n|^2)$. A finite average uses $d=1/n$ for $n>0$. The formula with arbitrary $d$ alone implies no probabilistic normalization.

**Lean** · [S1 · N · Factorization](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL107Window.lean#L95-L102) · [S1 · N · Determinant](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL107Window.lean#L108-L112)

### A test for the proposed relaxation

For $q=3,m=2$ take positive roots and remove the common parity. The comparison treats precisely $\lambda=1/9,1/27$. Its two-frequency torus translation by $\theta$ has Haar averages for every continuous observable and starting point. Yet every nonconstant Fourier character $\chi$ has zero mean and satisfies

$$
 \left|\int\overline{\chi(x)}\chi(x+n\theta)\,dx\right|
 =|\chi(n\theta)|=1.
$$

Thus equidistribution gives no decay of those correlations. The native single-port calculation uses its own nonresonant multiplier $w$. With $u_j=w^ju_0$ it gives $(w^m-1)\sum_{j<n}u_j^m=u_n^m-u_0^m$ by telescoping. Two inputs at this common frequency keep their dot product.

**Lean** · [X3 · N · Prefix](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0198/GenesisDRPPhaseMeasure.lean#L103-L117) · [X3 · N · Dot product](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0198/GenesisDRPPhaseMeasure.lean#L176-L190) · [S2 · C · Gains](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/JointTorus/CL57Scalar.lean#L12-L12) · [S2 · C · Averages](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/JointTorus/CL57Torus.lean#L195-L205) · [S2 · C · Correlation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/JointTorus/CL57Torus.lean#L187-L193)

A separate native example uses the fixed five-factor Haar word and two explicit packets. For every time each packet has total resolved weight one, while the two second weights form the unordered pair $\{0,16/25\}$. A common limit would force their difference to approach zero, contradicting this gap. The read and the word are essential to this example.

**Lean** · [S3 · N · Gap](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0174/GenesisHaarNonRelaxation.lean#L247-L259) · [S3 · N · No common limit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0174/GenesisHaarNonRelaxation.lean#L280-L308)

## 15 · Four tests for a reduction

### An exterior edge can be invisible in a static problem

On a finite tree, deleting one terminal while retaining a nonempty boundary updates the Dirichlet-to-Neumann matrix by one Schur step. The pivot is positive along a valid elimination schedule. Harmonic extension preserves the boundary energy.

**Lean** · [X6 · N · Elimination](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Response/LocalStar/TreeSchur.lean#L77-L126) · [X6 · N · Pivots](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Response/LocalStar/TreeSchur.lean#L239-L285) · [X6 · N · Boundary energy](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Response/LocalStar/TreeSchur.lean#L144-L154)

For a nonempty terminal list covered exactly by a finite response chart of positive arity, the free minimizer has zero drop and cost on each oriented edge outside the chart hull. In fact, for prescribed terminal data, minimum $E$ and a competitor $V$ of energy bounded by $M$, the native result is $\mathrm{cost}_e(V)+E\le M$ for each such edge. Taking the minimizer itself gives the assertion.

**Lean** · [D1 · N · Competitors](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G0j24ExteriorEnergyVisibility.lean#L84-L107) · [D1 · N · Drop](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G0j24ExteriorEnergyVisibility.lean#L31-L57) · [D1 · N · Cost](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G0j24ExteriorEnergyVisibility.lean#L59-L73)

### Elimination at a new parameter

For $d\ne0$, subtracting the stationary value from $k+2rz+dz^2$ gives $d(z+r/d)^2$. In the finite real comparison set $D=M_I+tK_I,\ Q=M_B+tK_B$ with $M_I>0,\ K_I\ge0,\ t\ge0$. Suppose $K_B+K_IL=0$. Completing the square gives

$$
 \begin{aligned}
 &(P+Q^\top L+L^\top Q+L^\top DL)-(P-Q^\top D^{-1}Q)\\
 &\quad =(M_B+M_IL)^\top D^{-1}(M_B+M_IL).
 \end{aligned}
$$

Indeed $Q+DL=M_B+M_IL$. Adding a pendant in the two-terminal example changes every entry by $1/(2+t)-1/(2+t+t/(1+t))$. It vanishes at zero and is positive for $t>0$. D1, Section 10, uses $K+zM$. There $Q+DL=z(M_B+M_IL)$, giving an extra factor $z^2$ for the static lift.

**Lean** · [D1 · N · Pivot](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0093/DynamicSchur.lean#L30-L40) · [D2 · C · Matrix identity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/DynamicSchur/DynamicSchurBridge.lean#L64-L75) · [D2 · C · Pendant](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/DynamicSchur/DynamicSchurBridge.lean#L199-L202) · [D2 · C · Sign](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/DynamicSchur/DynamicSchurBridge.lean#L210-L216)

### An isometric shift can leave a defect

For the ambient pair shift $T$, the backward map $S$ is its adjoint and $ST=\mathrm{I}$. The shift fixes the complementary component. In the pair coordinates its image consists exactly of sequences with the first two entries zero. The head defect $D=\mathrm{I}-TS$ thus gives a nonzero obstruction to surjectivity. Expanding $\mathrm{I}-T^2S^2=D+TDS$ gives two orthogonal defects on the actual completion because the head annihilates the shifted range. Under simultaneous conjugation by a pairing-preserving bijection $G$ the defect becomes $GDG^{-1}$, preserving the form $\langle x,y\rangle-2\langle x,Dy\rangle$ on transported inputs.

**Lean** · [X7 · N · Covariance](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0060/DefectTransport.lean#L105-L110) · [D3 · N · Adjoint](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0059/AmbientShiftLaws.lean#L39-L42) · [D3 · N · Range](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0059/ShiftDefect.lean#L124-L141) · [D3 · N · Transport](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0060/OmegaDefectBridge.lean#L29-L32) · [D3 · N · Orthogonality](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0060/OmegaDefectBridge.lean#L34-L36)

### A reduced multiplier leaves the read ambiguous

On a computed terminal hull pinned at a listed terminal, the product of single-cut factors sends $A_{xy}$ to $c^{d(x,y)}A_{xy}$ for listed $x,y$ and rational $c$. Each separating edge contributes once. Parameters multiply under composition and the diagonal sum is fixed. For one cut write $\sigma_x=\pm1$ for its side. Its factor is both

$$
 c+(1-c)\mathbf{1}_{\sigma_x=\sigma_y}
 =\tfrac12\big[(1+c)+(1-c)\sigma_x\sigma_y\big].
$$

These two decompositions specify the same action on entries. The identity alone chooses no readout instrument and assumes no positivity for arbitrary rational $c$.

**Lean** · [F1 · N · Hull](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL112Hull.lean#L122-L126) · [F1 · N · Product](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL112Channel.lean#L92-L97) · [F1 · N · Trace](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL112Channel.lean#L77-L80) · [F1 · N · Signs](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL112Channel.lean#L59-L65)

## 16 · Three inequivalent statistical questions

### Which child labels resolve the identity?

On the full edge completion the child maps $S_i$ satisfy $S_i^*S_j=\delta_{ij}\mathrm{I}$. For any finite duplicate-free label list $L$, the projection $\sum_{i\in L}S_iS_i^*$ misses every omitted range. It resolves the identity on the selected history space, where a nonzero edge coordinate requires *every* ancestor label to lie in $L$. This condition is stronger than observing just the most recent label.

A spine seed, its first nonzero branch, and a deeper side edge are distinguished by normal forms. For the latter, equality forces the same spine height, first nonzero label, intervening word and final label. This is a coordinate uniqueness statement on the tree.

**Lean** · [X2 · N · Side edges](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0136/BranchingWord.lean#L23-L33) · [X2 · N · First branch](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0136/BranchingWord.lean#L60-L66) · [X2 · N · Finite adjoint](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0136/BranchingAdjoint.lean#L41-L56)

For nested selected lists $L_b\subsetneq L_d$, choose $c\in L_d$ with $c\notin L_b$. For nonzero-energy $x$, $S_cS_0x$ is orthogonal to every word with outer label in $L_b$. Thus the order of the two label sets cannot be exchanged in general. With a unit edge input, the squared distance to any finite combination of such reversed words is at least one.

**Lean** · [K1 · N · Full space](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CompletedBranchingRelations.lean#L25-L34) · [K1 · N · Histories](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0137/CompletedBranching.lean#L534-L535) · [K1 · N · Resolution](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CompletedBranchingRelations.lean#L50-L61) · [K1 · N · Gap](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL30NativeFactorization.lean#L135-L146)

### Can one height balance hold for translation and children?

Both a unit translation and a child edge raise height by one. Translation commutes with the child action, and a projected response obeys the selected Kirchhoff law $\sum_{i\in L}S_i^*P_a=P_a$ for the corresponding list. In a compatible algebra representation the proposed KMS balance at inverse temperature $\gamma$ requires

$$
 \phi(UU^*)=e^{-\gamma}\phi(U^*U)
$$

for each degree-one operator under test. A unitary translation forces $e^{-\gamma}=1$. Two orthogonal child isometries would then have range projections of state value one each, impossible for a normalized positive state.

For the separate bound, use the faithful branching representation with self-adjoint cut and the canonical child list $L=L(a)$ selected for that cut. Put $m=|L|>1$, $V=r\sum_{i\in L}S_i$, $r^2=1/m$. The additional assumption $\phi(V^i(V^*)^j)=\delta_{ij}m^{-i}$ for all $i,j$ gives $\phi(P_a)\le(m-1)/(m+1)$. The choice of $L(a)$ enters the Kirchhoff identity.

**Lean** · [K2 · N · Height](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0135/BranchingDegree.lean#L33-L36) · [K2 · N · Balance](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CompletedBranchingRelations.lean#L260-L264) · [K3 · C · Obstruction](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HeightKMS/ActualHeight.lean#L64-L70) · [K3 · C · Cut bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HeightKMS/ActualHeight.lean#L120-L145)

### What survives at the critical prefix weight?

On the mean-free uniform boundary comparison, prefix ranges miss the vacuum projection. The normalized generator is $\log(\alpha_n/(q-1))=n\log q$ on the Haar basis. Summing over the $m_n$ states gives

$$
 Z_{\rm norm}(\gamma)=\frac{q-1}{1-q^{1-\gamma}},\qquad \gamma>1 .
$$

The unshifted generator adds $\log(q-1)$ and multiplies the partition sum by $(q-1)^{-\gamma}$. At one the series diverges. Nevertheless, for fixed prefix words $u,v$ the normalized Gibbs moment of $S_uS_v^*$ tends from $\delta_{uv}q^{-\gamma|u|}$ to $\delta_{uv}q^{-|u|}$. These moments belong to the prefix model. They do not supply a common height state above.

**Lean** · [K4 · C · Generator](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/NormalizedGauge.lean#L16-L20) · [K4 · C · Vacuum](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/BoundaryGaugeBinding.lean#L90-L102) · [K4 · C · Sum](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/GibbsWeights.lean#L111-L116) · [K4 · C · Moments](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/BoundaryGaugeBinding.lean#L180-L185)

## 17 · What can actually relax?

### Averaging a selected operator

On the selected complex Hilbert representation with $q$ child maps, take the averaged transfer $\mathcal L(X)=q^{-1}\sum_i S_i^* X S_i$. For the orthogonal projection $M$ onto the flow space, the exact comparison gives

$$
 \mathcal L^n(M)=p\mathrm{I}+q^{-2n}(M-p\mathrm{I}),\qquad p=\frac{q-1}{q+1}.
$$

In the norm closure of the word span every fixed observable tends in norm under iteration to a scalar multiple of the identity. Convergence on its unit ball is nonuniform. At each $n$, an $n$-fold extension of a one-letter range projection has norm at most one, eventual limit $q^{-1}\mathrm{I}$, and distance $1-1/q$ from this limit at time $n$. This averaging acts on operators. The two resolved histories of Section 14 evolve by one fixed word.

**Lean** · [K5 · C · Flow space](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/AveragedChannel/Application.lean#L72-L76) · [K5 · C · Rate](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/AveragedChannel/Application.lean#L78-L84) · [K5 · C · Closure](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/AveragedChannel/Application.lean#L86-L91) · [K5 · C · Unit ball](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/AveragedChannel/Application.lean#L93-L101)

### A supplied filter can lower a rate

At binary width a balanced child block with entries $(t,-t)$ spans a single line at its word. The chosen unit directions at distinct words are orthogonal. Within the base range an input orthogonal to all of them is zero.

**Lean** · [X5 · N · One line](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0103/BinaryBlockReadout.lean#L34-L58) · [X5 · N · Distinct words](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0103/BinaryBlockReadout.lean#L31-L32) · [X5 · N · Totality](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0103/BinaryBlockReadout.lean#L60-L65)

On the binary two-mode chart the negative square of the wave generator supplies rates $1,2$. For $x^2+y^2=1$ set $\rho=x^2+2y^2$. Removing the radial component from $(x,2y)$ leaves the Ritz tangent

$$
 (x,2y)-\rho(x,y)=(-xy^2,x^2y),\qquad \lVert (-xy^2,x^2y)\rVert ^2=x^2y^2 .
$$

The native map is nonadditive. If the supplied filtered pair $(cx,cry)$ also has length one, $x^2,y^2,c^2>0$ and $r^2<1$, its rate strictly decreases. Indeed its second weight is $r^2y^2/(x^2+r^2y^2)<y^2$. This update includes a normalization absent from the free wave.

**Lean** · [F2 · N · Binding](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL114Ritz.lean#L118-L125) · [F2 · N · Tangent](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL114Ritz.lean#L103-L116) · [F2 · N · Nonlinearity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL114Filter.lean#L74-L92) · [F2 · N · Strict drop](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/CL114Filter.lean#L42-L49)

### A finite energy window can hide a phase

For the tapered O6 construction fix $m>0,\ r\ge0$. Its gains $g_j=r(m-j)(j+1)/m$, $0\le j\le m$, give levels $g_j+g_{j-1}$ with $g_{-1}=0$. Adjacent gaps are $2r-(4j+2)r/m$, hence $r,-r$ for $m=2$. On the entire inlet a fixed positive forward drift $d$ at every age would imply expectations $e_j\le e_0-jd$ on unit directions, contradicting any lower bound.

In the mirrored window every $xW_0+yV_0$ has eigenvalue $r$ when nonzero. Its first two bank amplitudes under the outlet are $-\beta y$ and $-\beta(x+ay)$. For $x=1,y=\pm1$, the initial energies and first bank squares agree. The second squares differ by $4a\beta^2>0$. Thus even exact level information can miss the sign needed for a future read.

**Lean** · [V1 · N · Gaps](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0204/FoilO6EnergyGaps.lean#L134-L164) · [V1 · N · Drift](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0204/FoilO6BilateralEnergyObstruction.lean#L195-L225) · [V2 · N · Level](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeO6SeamResponse.lean#L40-L57) · [V2 · N · Second read](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeO6SeamResponse.lean#L97-L104) · [V2 · N · Sign](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeO6SeamResponse.lean#L208-L218)

## 18 · What makes a shell autonomous?

### Eliminating the hidden state

Write $Q=\mathrm{I}-P$ for the discarded part of an orthogonal cut. For a response word $U$ let $T_n=PU^nP$. The calculation in Section 1 extends to

$$
 T_{m+n}-T_mT_n=PU^mQU^nP .
$$

For an additive step $U$, $x_n=U^nx_0$, repeated substitution into $Qx_{n+1}=QUQx_n+QUPx_n$ gives

$$
 Qx_n=(QU)^nQx_0+\sum_{j=0}^{n-1}(QU)^{n-1-j}QUPx_j .
$$

Even with $Qx_0=0$ the second term may feed back into the read. Conversely, a vanishing return on initially visible data need not suppress the effect of an independently prepared $Qx_0$.

**Lean** · [R5 · N · Return term](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0001/Reduction.lean#L93-L102) · [R5 · N · Elimination](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0105/Memory.lean#L44-L64) · [R5 · N · Budget](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0105/Memory.lean#L71-L79)

### How much accuracy can one snapshot buy?

In the two-port example take the entry unit state and its swapped companion. They have identical regional views. After one step the weights at the port labelled false are $4/9$ and $1/9$. Every scalar prediction $b$ from this view therefore satisfies

$$
 \max\{|b-4/9|,|b-1/9|\}\ge 1/6 .
$$

The constant $5/18$ attains equality on this pair. For exact prediction one can identify two inputs when all their future reads agree, including time zero. Advancing one step respects this equivalence. Any encoding that gives every future read must separate distinct classes. This coarseness statement gives no finite dimension bound.

**Lean** · [R6 · N · View](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0160/GenesisRegionalReduction.lean#L142-L146) · [R6 · N · Weights](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0160/GenesisRegionalReduction.lean#L148-L162) · [R6 · N · Error](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0160/GenesisRegionalReduction.lean#L347-L363) · [R6 · N · Futures](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0160/GenesisRegionalReduction.lean#L60-L67)

### A full shell that does close

On the binary spine take nested holding and downstream cuts $P_0,P_1$ at heights $z+1,z+2$, respectively. Write $K=P_0-P_1$, and let $h$ be the unit root contrast at $z+1$, rebased to the common pin. The selected five-reflection step with translation by $-1$ preserves both ranges forward. For $P_0x=x$ the full shell after one step has rank at most one, with equality as a map since $Kh=h$.

$$
 KUx=\tfrac45\langle x,h\rangle h,\qquad
 KU^nx=(\tfrac45)^n\langle x,h\rangle h\quad(n\ge1).
$$

Indeed the downstream component has zero shell return, so we can iterate on $h$. The downstream and shell energies sum to $\lVert x\rVert ^2$ at every step. From the first read onward the retained energy ratio is $16/25$ whenever the denominator is positive. No projection is inserted during this run. Forward invariance does not imply backward invariance, as the aperture example shows.

**Lean** · [R7 · N · Holding](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0141/HoldingInvariance.lean#L45-L55) · [R7 · N · Aperture](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0148/DirectedAperture.lean#L268-L272) · [R8 · N · Full shell](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/HoldingShell.lean#L240-L266) · [R8 · N · Orbit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/HoldingShell.lean#L327-L348) · [R8 · N · Balance](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/HoldingShell.lean#L352-L370)

## 19 · Weak limits and the arm domain

### A fixed observer at a widening star

At a fixed pin $p$ let $P_p$ mask all edges with source $p$. Use width indices $q_n,w_n$, whose actual arities are $q_n+2,w_n+2$. Let $A_n$ be $2r_n$ steps of the admitted-star word. Suppose $q_n$ grows beyond every bound, $w_n\ge q_n$ and the associated cosine read converges to $\ell$, with $\ell^2\le1$. On the same named energy space, for every fixed $x,y$,

$$
 \langle A_nx,y\rangle \longrightarrow\langle V_\ell x,y\rangle ,\qquad
 V_\ell=\mathrm{I}-P_p+\ell P_p .
$$

With $w_n>q_n$, choose an admitted label at each stage. Let $\Delta_n$ be the actual distance of its root unit mode from its image under one two-step block. If $r_n\Delta_n\to s\ge0$, the native dyadic phase relation at $s$ determines a unique $\ell$ and gives the same weak limit. The converging scale is an input to this theorem.

**Lean** · [T4 · N · Fixed tests](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClockLimit.lean#L86-L92) · [T4 · N · Chord](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierChordScale.lean#L28-L39) · [T4 · N · Uniqueness](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/NativePhaseLimit.lean#L144-L144) · [T4 · N · Scaled limit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedChordWeak.lean#L135-L145)

On a unit root edge $e$, $\lVert V_\ell e\rVert ^2=\ell^2$. For $|\ell|<1$ this rules out strong convergence since every $A_n$ preserves energy. Here $V_0^2 e=0$, whereas $V_{-1}e=-e$. This comparison concerns these visible operators on that edge. It gives no general product rule for weak limits.

**Lean** · [T4 · N · Energy split](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClock.lean#L64-L76) · [T4 · N · Composition](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClockLimit.lean#L94-L105)

### Two reasons to keep track of domains

Every tracked boundary vector can be approximated in norm by inputs in the native Haar operator graph. The graph is closed relative to the specified convergence data. Already at binary width there is an explicit vector in the form domain with no operator value. This supplies a native domain test alongside the classical comparison of Section 5.

**Lean** · [H4 · N · Density](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G460HaarGraphClosedness.lean#L102-L113) · [H4 · N · Closure](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G460HaarGraphClosedness.lean#L83-L100) · [H4 · N · Strict inclusion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G465StrictHaarOperatorDomain.lean#L92-L95)

On a lateral arm use the finite span of the modes $X_j$. Counting nested range projections gives $NX_j=jX_j$. The raising and lowering maps satisfy

$$
 AX_j=w_jX_{j+1},\quad DX_0=0,\quad DX_{j+1}=w_jX_j,\quad
 AD=rN\ \Longleftrightarrow\ w_j^2=(j+1)r\ \text{for all }j .
$$

The equivalence follows by applying $AD$ to each mode. For the canonical weights and $r>0$, the maps are adjoint on this core, $DA-AD=r\mathrm{I}$, and $\ker D$ is the vacuum line. Neither map is bounded there. No single finite response expression gives $N$ on the arm. For $m>0$ the tapered levels in Section 17 are $r(2j+1)-2rj^2/m$. The error vanishes at fixed $j$, yet the moving top $j=m$ still has level $r$.

**Lean** · [V3 · N · Weights](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GCount.lean#L275-L331) · [V3 · N · Commutator](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L97-L107) · [V3 · N · Vacuum](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L172-L201) · [V3 · N · Obstruction](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GCount.lean#L416-L425) · [V3 · N · Error](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160ArmVacuum.lean#L106-L120)

## 20 · What a loaded contact conserves

### A fixed rule can select different turns

In the radiative contact, two real reads of the state $x$ give a pilot $p(x)$ and a slot $i(x)$. A selected rotation acts on the contact plane, followed by a fixed transport $T$. In abbreviated notation the update is

$$
 C(x)=T R_{\operatorname{turn}(p(x)i(x))}x .
$$

The construction supplies a two-sided inverse and preserves the total energy of each state. A zero slot gives $C(x)=Tx$. The choice of the function of the reads is part of the construction. Preserving all cross pairings is a further condition. For maps of the full real energy space the exact test is

$$
 \langle Ux,Uy\rangle =\langle x,y\rangle \ \text{for all }x,y
 \quad\Longleftrightarrow\quad U\text{ is additive and preserves energy}.
$$

The forward implication follows by expanding the squared norm of $U(x+y)-Ux-Uy$. The reverse uses polarization.

**Lean** · [L3 · N · Control](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LoadedContact.lean#L67-L67) · [L3 · N · Turn](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/RadiativeContact.lean#L48-L48) · [L3 · N · Transport](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/RadiativeContact.lean#L49-L49) · [L3 · N · Quiet slot](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/RadiativeContact.lean#L108-L109) · [L3 · N · Pair test](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/CommonExecution.lean#L94-L101)

### Changing the order

A separate intrinsic contact test fixes exterior data $q$, a positive amplitude $r$, and $u,t$ with $ut=1$. On the same prepared input the two selected orders are reversible and agree in energy. Their distinguished scalar reads are $r$ and $-r$. Now keep the rank contact fixed and prepare two inputs using $t$ and $-t$. If $(2r)^2>0$, no sequence of maps preserving all cross pairings can converge in the completion on both inputs to the two corresponding contact outputs. A common isometry would preserve the input pairing in the limit. The obstruction concerns this pair and this mode of convergence.

**Lean** · [L3 · N · Inverses](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/IntrinsicExecution.lean#L63-L67) · [L3 · N · Order](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/IntrinsicExecution.lean#L83-L91) · [L3 · N · Two inputs](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/IntrinsicExecution.lean#L93-L115)

### A conserved energy must pass the exchange test

For the specified donor-reloading step $G$, take the normalized reserve and donor modes $a,m$ at indices $0,3$ of the selected arm. Direct evaluation gives

$$
 Gm=a,\qquad Ga=m,\qquad Q\circ G=Q\ \Longrightarrow\ Q(a)=Q(m).
$$

A resting meter preserves its own graph energy. On the full coupled word the two-tick graph expression $Q_0(x)=\langle L_0,x\rangle ^2+\langle L_1,x\rangle ^2$ takes values $1,0$ at $a,m$. It fails this test. For a positive rate and a window index above three the window energy even increases strictly from $a$ to $Ga$.

**Lean** · [L4 · N · Meter](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/Res17Hamilton.lean#L87-L96) · [L4 · N · Exchange](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergySwap.lean#L56-L58) · [L4 · N · Weights](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergySwap.lean#L72-L75) · [L4 · N · Failure](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergySwap.lean#L82-L86) · [L4 · N · Window](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergySwap.lean#L99-L105)

These calculations restrict the energy one can attach to the chosen word. They leave open how a loaded preparation would select the switching rule and the time scale used for a physical record in Paper E.

## 21 · Scope, editions and verification

### How the papers fit together

[F0, archived](https://github.com/antaris82/b-ary_tree/tree/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper) — J. Seeck (ed.), *Reconstructing Arithmetic from Finite Words*, 15 October 2026. The frozen Lean 4.28.0 edition gives background on names and words. D2 uses Lean 4.35.0 for the native calculations.

[A, Foundation](https://github.com/antaris82/CNNA-Research/blob/8c7f0795e27a805d37e1ab5d1c5e43045bf7a3eb/evidence/chatgpt/cnna-paper-a-foundation-ea92ffe2/CNNA_Paper_A_Foundation_EN.tex) — Sections 9–11 separate child-coordinate spaces and the ray boundary. Sections 13–14 specify Cauchy names and the scope of completeness used in Sections 6 and 10 here.

[A, §§ 3–4, 6–8](https://github.com/antaris82/CNNA-Research/blob/8b043507a002faa25fad26d32ff1ecc9f0985a18/evidence/chatgpt/cnna-paper-a-omega-merged/CNNA_Paper_A_EN.tex) — The boundary, the binary–ternary reflection and the oscillator supply three different constructions. Sections 2–4 specify the chart for wave transport. Sections 6–7 identify what is lost at a cut. Reversing the product reverses its phase on the chosen plane.

[D1, §§ 5–6, 8–10](https://github.com/antaris82/CNNA-Research/blob/2f9a29e5a8b808f4a0990abc1799fa0f4101ef0f/evidence/chatgpt/paper-d1-hs-5f770d23/CNNA_Paper_D1_EN.tex) — Its inverse-square trace gives (2.1). The depth-one angle fixes the single-path gain in Section 7. Section 15 compares the two parameter conventions for elimination. The sieve product has no time index.

[E, R3.1](https://github.com/antaris82/CNNA-Research/blob/3c5a909fe846647f633da67c19603b675112b9cc/evidence/chatgpt/paper-e-r3-1-5f770d23/main.tex) — The [calibration](https://github.com/antaris82/CNNA-Research/blob/3c5a909fe846647f633da67c19603b675112b9cc/evidence/chatgpt/paper-e-r3-1-5f770d23/carrier.tex#L65-L79) uses $(-3/4,\sqrt7/4)$. A return, an emitted score and a protected registration are distinct operations. Sections 8–13 construct and test the first two. E compares doses on one input. A compares preparations at one analyser.

### Reading the evidence

Project references point to [`d78726ea42cc`](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37). The R2 proof sources are frozen at [`7f3a68dcd6b8`](https://github.com/antaris82/CNNA-Research/tree/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2). Each source reference supports a specified step. The interpretation of the formulas is part of the argument here.

**N** The project uses its own numbers, named completions and equality relations, with no Mathlib import on this path. The earlier host checks cover the 127 cited native modules and 436 declarations at the project revision.

**C** The Mathlib comparison retains its own carriers and hypotheses for torus transport, real $L^2$, Gibbs functionals and operator norms. The 51 comparison declarations were checked against the source in this revision.

**P** Theorem 8, Corollary 11 and Theorem 12 have mathematical proofs and new Lean 4.35.0 drafts using the standard library and the native project. Appendix A separates the scalar assumptions from their interpretation. Host elaboration, kernel replay and axiom checks for these drafts remain pending.

### What remains open

A physical clock requires stable identification of changing modes. Autonomous switching needs a dynamical choice of grid, preparation and feedback law together with an energy source. A finite observation alone cannot exclude later return.

–-

Editorial responsibility · Jan Seeck  
Draft and source checks · OpenAI ChatGPT  
Review copy for Dot and Claude

## A · Proofs at the observation scale

### A.1 · Subdividing time

Let $E(y)$, for $y\ge0$, be the supremum of zero and all $(1-u)^m$ with $m\ge1$, $0\le u\le1$ and $mu=y$. Over the reals this is $e^{-y}$. Indeed each product is at most $e^{-y}$, and the sequence with $u=y/m$ approaches it by Euler's formula. The Lean proof works directly with the supremum and uses no logarithm.

Induction gives $1-ku\le(1-u)^k\le1-ku+(ku)^2$. To compare $nd=me$ with $n,m>0$, subdivide by $u=d/m=e/n$. First $1-e\le(1-u)^n$, then $(1-u)^m\le1-d+d^2$. The power gap on $[0,1]$ yields

$$
 (1-e)^m\le(1-u)^{nm}\le(1-d)^n+nd^2 .
$$

Taking the supremum gives the upper error in Section 9. The original mesh gives the lower bound. At zero mass the value is one.

To compare $E(x)$ with $E(y)$, use $x=nd$. If $y\le n$, compare with the mesh $y/n$ at the same $n$. Otherwise $(1-d)^n\le1-d\le n-x<y-x$. Taking suprema and reversing the roles proves the Lipschitz bound.

**Lean** · W8 · P · [Supremum](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L110-L113) · [Euler value](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L118-L118) · [Block estimate](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L47-L70) · [Lipschitz](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L128-L162) · [Fixed mass](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Window.lean#L164-L184)

### A.2 · From chords to radians

The angle interface uses the cosine addition law, its order on a semicircle and its sign on a quadrant. The unit of angle is arc length on the unit circle. Explicitly, $u^2$ is the least upper bound of
$P_j(u)=4^j f(u/2^j)$ for $0\le u\le\pi$. These are squared lengths of inscribed regular subdivisions. This normalization fixes the coefficient in the limit.

In particular $f(u)\le u^2$. Put $a=u/2$. The identity $4f(a)=f(u)+f(a)^2$ and induction give $P_j(u)\le f(u)+u^4$, since $4P_j(a)\le f(u)+5a^4\le f(u)+u^4$. Taking the least upper bound proves

$$
 0\le\theta^2-N^2 f(|\theta|/N)\le\theta^4/N^2 .
$$

**Lean** · B12 · P · [Angle data](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Arc.lean#L21-L30) · [Chord estimate](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Arc.lean#L46-L73) · [Winding](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Endpoint.lean#L45-L57) · [Trimming](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Endpoint.lean#L59-L90) · [Finite induction](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Arc.lean#L148-L196)

### A.3 · What passes from the native bank to the scalar model?

The transfer uses an order-preserving unital ring map from the project numbers to a linearly ordered field with decidable comparisons. A tree count is read as its word length. For $x=1/q$ the native gap becomes $x^2(1-x)$. Applying the map to the squared sine and the bank identity gives the scalar expressions in Sections 9 and 11. For Section 12 a signed angle list must describe the endpoint, and the cosine of each magnitude must equal the corresponding read of the unit-pair dot product. The optimizer exists in the angle model. The bank transfer evaluates a supplied realization. Construction of these scalar and angle interfaces on all native names remains separate.

**Lean** · D2 · P · [Map](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L18-L25) · [Amplitude](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L51-L56) · [Loss](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L58-L64) · [Cost](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L124-L139) · [Dot products](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L196-L219) · [Bound](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L221-L227) · [Attainment](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L229-L240) · [Limit](https://github.com/antaris82/CNNA-Research/blob/7f3a68dcd6b86575117be0814d0981509d408ebe/evidence/chatgpt/paper-d2-r2-caadc2cb/D2/Native.lean#L242-L251)

## B · Reading the constructions

### From the boundary to a region

A *pin* fixes a reference vertex for a representative of the energy data. It does not impose a root on $\Omega$. A *name* gives approximants and the accuracy data required by the completion. Its class is the represented point. A *gradient packet* is a finite collection of edge differences used to approximate energy data.

In Section 6 an *anchor* indexes a region and its response projection. A *cofinal track* visits regions in increasing order and eventually dominates every fixed region. The track tells us where to look. The modulus tells us how far out to look for a specified accuracy. A *source reference* in the margin or below a result links to Lean code.

### From one step to a history

A *word* is an ordered composition of maps. The five-factor Haar word in Section 14 fixes the five factors before either input is chosen. A *lateral site* provides the distinct arms beside the chosen direction used for the inlet, bank and outlet. The label *O6* in Section 17 names the particular window construction whose gains are displayed there.

The *two-port* test resolves two alternatives at a receiver. A *holding cut* retains the larger of two nested regions, and the shell is its difference from the downstream cut. The *aperture* example tests whether the smaller set of accessible states also survives an inverse step.

### From a contact to an observable

In a *radiative contact*, a pilot and a slot determine the turn before transport. The *rank contact* in Section 20 is the specific update tested on the two signed preparations there. The *donor-reloading step* exchanges a reserve mode and a donor mode. A *resting meter* is evaluated with that exchange absent. An invariant of the isolated meter has to pass the exchange test before it can serve as an invariant of the coupled evolution.

### Why the linearity assumption in Section 1 matters

Identify the plane with $\mathbb{C}$ and let $Pz=\operatorname{Re}z$. The map

$$
 Rz=\exp\!\left[\frac{i\pi}{4}(2|z|^2-1)\right]z
$$

preserves length and is inverted by reversing the angle. At $1$, the first two iterates are $e^{i\pi/4}$ and $i$. Both components of the first iterate have length $1/\sqrt2$, where $R$ fixes every point. Thus the left side of (1.1) at $1$ is $-1/\sqrt2$ and the right side is zero. This counterexample tests the general hypothesis. It makes no identification with the specific contact of Section 20.

## C · Related mathematical constructions

### Response planes and stationarity

[P. R. Halmos, *Two subspaces* (1969)](https://doi.org/10.1090/S0002-9947-1969-0251519-5) gives the general setting for the two projections in Sections 6–7. The tree computation selects the principal plane and angle for a specified pair of regions. The sampling questions depend on which part of the state the region retains.

The discrete variational principle of [J. E. Marsden and M. West, *Discrete mechanics and variational integrators* (2001)](https://doi.org/10.1017/S096249290100006X) puts Section 3 in context. Our calculation evaluates the endpoint variation and gives a path on which stationarity fails to imply minimality.

### Heat on a boundary

[S. V. Kozyrev, *Wavelet theory as p-adic spectral analysis* (2002)](https://doi.org/10.1070/IM2002v066n02ABEH000381) relates wavelets to a spectral operator. [J. Kigami, *Dirichlet forms and associated heat kernels on the Cantor set induced by random walks on trees* (2010)](https://doi.org/10.1016/j.aim.2010.04.029) constructs a boundary form from a walk. Our rates enter through the response spectrum in Section 2. Identifying either comparison with this operator would require matching the measure, domain and normalization.

### Contacts and local propagation

For repeated interactions see [F. Ciccarello, S. Lorenzo, V. Giovannetti and G. M. Palma, *Quantum collision models* (2022)](https://doi.org/10.1016/j.physrep.2022.01.001). Here the incoming data and the record occupy orthogonal directions in one energy space. The balance in Section 10 explicitly keeps the older record. No tensor independence of fresh inputs is used.

[T. Farrelly, *A review of quantum cellular automata* (2020)](https://doi.org/10.22331/q-2020-11-30-368) supplies a comparison for the locality question in Section 13. Our finite propagation statement refers to components of the cell profile and a radius measured in cells.

### Branching and equilibrium

Compare [J. Cuntz, *Simple C∗-algebras generated by isometries* (1977)](https://doi.org/10.1007/BF01625776) and [D. Olesen and G. K. Pedersen, *Some C∗-dynamical systems with a single KMS state* (1978)](https://doi.org/10.7146/math.scand.a-11740). Section 16 asks whether the *same* height balance can include both child isometries and a unitary translation. Its separate bound on a cut requires diagonal moments for the selected branch sum.

### Memory after elimination

[A. J. Chorin, O. H. Hald and R. Kupferman, *Optimal prediction and the Mori–Zwanzig representation of irreversible processes* (2000)](https://doi.org/10.1073/pnas.97.7.2968) describes the memory produced by projection. Sections 1 and 18 retain the returned amplitude explicitly. The finite examples test when one read determines another and when additional history is indispensable.
