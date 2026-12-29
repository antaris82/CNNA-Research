# A two-channel measurement prototype

CNNA / PAPER E · PROTOTYPE R3.1 REVIEW DRAFT 29 DECEMBER 2026

Edited by Jan Seeck

**Abstract.** Each packet deposits two nonnegative doses of sum $`T>0`$. Two initially empty counters each charge $`T`$ per mark and subtract every affordable unit. If neither cumulative dose is an integer multiple of $`T`$ at a positive block endpoint, the first packet yields no mark and every subsequent packet yields exactly one. A rotation fixes the order. For each finite train we construct an installation that reproduces the marks at settled checkpoints. In the calibrated model the waiting tail decays exponentially and the least common pause grows logarithmically. The upper bound uses algebraic separation, still open in native Lean. In a separate receiver two preparations give the same second threshold outcome despite different signed amplitudes and opposite reserve debits. We distinguish marks, records and physical clicks and give a test on adjacent original indices.

<a name="paper-sec-question"></a>

## 1 · The question

Suppose two separated receivers see the same train of packets. Neither has a wire carrying the other receiver's decision. Can the two registers nevertheless advance, between them, by exactly one unit per packet? If they do, what physical event has occurred?

Consider a balanced splitter. One excitation and a vacuum input give $`(\vert 1,0\rangle+i\vert 0,1\rangle)/\sqrt{2}`$. Each number mean is $`1/2`$ and the mean of their product is zero. A coherent input of mean occupation one and a vacuum input give independent coherent outputs with the same means and product mean $`1/4`$. The two means therefore leave even the product moment undetermined. Binary detector data require a response model.

A *dose* is an additive quadratic quantity and a *mark* an integer increment. The source transfers a packet, the line receives it at injection and capture removes the arriving amplitude. A cell reaches *completion* when its entire ready component has moved to record modes. A *click* is an observed detector response in a specified time window. Theorem [4.2](#paper-th-installation) equates marks and completions at specified checkpoints. Appendix [I](#paper-app-index) lists the assumptions and the formal scope of each result.

#### The quantifiers

Choose the train length first. Both arms share a calibration and a prepared source. The installation runs without a list of future marks. Its resources depend on the chosen horizon.

### GUIDE TO THE PAPER

| Main argument | PDF p. | Proofs and reference | PDF p. |
| --- | --- | --- | --- |
| [Apparatus and model comparison](#paper-fig-setup) | [2](#paper-fig-setup) | [Prices, drift and lag frequencies](#paper-app-arithmetic) | [18](#paper-app-arithmetic) |
| [Carrier and packet](#paper-sec-carrier) | [3](#paper-sec-carrier) | [Transport and geometry](#paper-app-stations) | [20](#paper-app-stations) |
| [Exclusive marks](#paper-sec-counts) | [6](#paper-sec-counts) | [Finite gain and recurrent gaps](#paper-app-receiver) | [22](#paper-app-receiver) |
| [Two local receivers](#paper-sec-installation) | [7](#paper-sec-installation) | [Settlement and waiting times](#paper-app-service) | [24](#paper-app-service) |
| [Coherent receiver and reserve](#paper-sec-coherence) | [10](#paper-sec-coherence) | [Source and clocks](#paper-app-source) | [27](#paper-app-source) |
| [The heralded experiment](#paper-sec-experiment) | [12](#paper-sec-experiment) | [Unitary gates and sharp bounds](#paper-app-unitary) | [32](#paper-app-unitary) |
| [The detector response principle](#paper-sec-response) | [14](#paper-sec-response) | [Discharge on the full carrier](#paper-app-reserve) | [35](#paper-app-reserve) |
| [Conclusion](#paper-sec-conclusion) | [17](#paper-sec-conclusion) | [Observation and other tests](#paper-app-extensions) | [38](#paper-app-extensions) |
| [References](#paper-sec-refs) | [45](#paper-sec-refs) | [Assumptions and clocks](#paper-app-index) | [42](#paper-app-index) |

**Source links.** Green labels open the cited lines. **Lean** marks integrated code, **Lean · archive** an earlier study and **Lean · CL** a partial study. **Check** marks a calculation. The [CL index](#paper-app-clmap) lists the project entries.

<a name="paper-fig-setup"></a>

### THE APPARATUS · TWO ALTERNATIVE READOUTS

```mermaid
flowchart LR
    S["Finite supply and pilot"] --> W["Signed writer"]
    W --> A["Path A · delay a_A"]
    W --> B["Path B · delay a_B"]
    A --> LA["Inlet A · local cell array"]
    B --> LB["Inlet B · local cell array"]
    A -.-> M["Joint coherent port · memory and markers"]
    B -.-> M
```

Solid paths feed two local receivers (H17). Dashed paths route the same two amplitudes to one coherent receiver instead (H19).

**Figure 1.** An emission has one row index and two arrival times. Comparing the inlets at equal row index compensates for flight time. Reading both amplitudes coherently requires additional routing. No amplitude is copied at the branch in this diagram.

**Which apparatus is being used?** The identifiers H1–H19 keep the link to the research log [[1]](#paper-bib-log). A later row can replace a preceding rule. In particular the last two rows have different inputs and neither supplies the mark train in the first row.

| Version | Operation and observable | Condition or obstruction |
| --- | --- | --- |
| H6 · Counter | At each contact subtract all affordable units. Read integer differences. | Both prices equal $`T`$. Start empty and exclude ties at positive endpoints. |
| H10–H11 · Fresh cells | Control a reflection by local excess. Measure projected weight and full releases. | A finite list can be matched. At fixed gain records may stay partial. |
| H12 · Self-contact | Revisit every old cell. Count eventual completions. | Two seeds can start before one has settled. Both can finish. |
| H13 · Held input | Admit the next sample after settlement. Count completed cells. | Waiting restores the count. The time per sample varies. |
| H14–H17 · Coupled run | Feed a triggered source through delays into the field and the local arrays. | A finite supply, pilot calibration and receiver service are required. |
| H18 · Control bank | Supply independent control factors to a unitary gate. Read a projection. | Matching a nonlinear scalar response costs extra preparation. |
| H19 · Coherent port | Exchange an arriving pair with blank sectors. Read contrast or markers. | The markers are correlated. No choice of a single outcome is made. |

### ONE EARLY RECORD IN ARM A · H17

| Transfer | Injection | Capture | Completion |
| --- | --- | --- | --- |
| 90 | 92 | 102 | 104 |

10 ticks in flight.

The early row of block three gives four different dates in the divided run on p. [9](#paper-par-record). The inlet receives it two ticks before its cell completes. Measuring from the launch omits the two ticks already spent in the delay line.

<a name="paper-sec-carrier"></a>

## 2 · Carrier, apparatus and packet

### 2.1 · What is inside the system?

Let $`\Omega`$ be the oriented rootless tree of the underlying construction [[2]](#paper-bib-studies). Each vertex has one parent, integer height and countably many children. A vertex can be described by a trunk coordinate and a finite side word. There is no first height. The child labels can also run through $`\mathbb{Z}`$. The bijection sending $`n`$ to $`2n`$ and $`-n-1`$ to $`2n+1`$ for $`n\ge0`$ relates this convention to natural labels. This relabelling entails no translation symmetry of the response.

**Lean** [Branch labels](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/SignedBranches.lean#L92-L101) · [Heights](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/SignedBranches.lean#L107-L108)

The tree indexes modes. The state space used for the reservoir calculation is a real Hilbert completion of the named Haar modes, with pairing $`\langle\, ,\,\rangle`$ and quadratic budget $`E(X)=\Vert X\Vert ^2`$. Finite budget permits infinitely many nonzero coefficients. Selecting six arms for a device, for example, leaves the countably many other branches and both height directions available. Propagation distance along a laboratory line will be a separate construction.

At the apparatus level specify orthogonal sectors

```math
{\mathcal{H}}_{\mathrm{app}}={\mathcal{H}}_{\mathrm{source}}\oplus{\mathcal{H}}_{\mathrm{lines}}
 \oplus {\mathcal{H}}_{\mathrm{field}}\oplus
 \bigoplus_{i=A,B}({\mathcal{H}}_{\mathrm{inlet,i}}\oplus{\mathcal{H}}_{\mathrm{cells,i}})
 \oplus{\mathcal{H}}_{\mathrm{out}}.
```

The squared norms of these sectors add. The last sector retains the parts sent away from the useful ports. Extra clocks and charged supplies belong to the initial state. We will use the mode equations of this space to specify an instrument. The embedding of *all* its controls in one microscopic law on $`\Omega`$ is an open identification. Appendix [G](#paper-app-reserve) gives a particular contact on the carrier for which the full exterior can be kept.

### 2.2 · An exact contribution from the unobserved modes

Let $`\Pi`$ select observed modes and split a fixed linear step into blocks on $`\Pi{\mathcal{H}}\oplus(I-\Pi){\mathcal{H}}`$. Write

```math
x_{n+1}=A x_n+B y_n,\qquad y_{n+1}=C x_n+D y_n .
```

Iteration of the second equation and substitution in the first give

<a name="paper-eq-memory"></a>

```math
x_{n+1}=Ax_n+BD^ny_0+
 \sum_{j=0}^{n-1}BD^{n-1-j}Cx_j .
\tag{2.1}
```

The middle term is the arriving part of the initial exterior. The sum is the return of earlier emissions. Even a vanishing $`y_0`$ removes only the former. The weight $`\Vert Ax_n+By_n\Vert ^2`$ also contains $`2\langle Ax_n,By_n\rangle`$, whose sign a table of regional weights omits. Dropping the exterior is exact for every initial state if $`B=0`$. Countable infinity alone implies neither coupling nor mixing.

The general criterion for a closed regional update is the fibre condition of [D2, §6](https://github.com/antaris82/CNNA-Research/blob/caadc2cb7e8c2d2cc5ed37e0071512d9ee1c9729/evidence/chatgpt/paper-d2-d78726ea/CNNA_Paper_D2_EN.tex). All full states with the same present read must have the same next read. Here, on the full direct sum with a linear step, this requires and suffices that $`B=0`$. On a restricted set of prepared states the condition need only hold on the allowed fibres.

For example, let $`e`$ span the observed line and set $`v=\sqrt{3}\sum_{j\ge1}2^{-j}e_j`$ in an orthonormal exterior. Then $`\Vert v\Vert =1`$. Rotate $`e,v`$ with coefficients $`c,s`$ and fix the complement. From $`e`$ the observed coefficient at step two is $`c^2-s^2`$, whereas iterating the compression gives $`c^2`$. The lost $`-s^2`$ is the sum of returns $`-3s^2\,4^{-j}`$. This example illustrates [(2.1)](#paper-eq-memory). For the specific inlet on $`\Omega`$ the signal at turn $`j+1`$ is a coefficient of the *same* initial vector at depth $`j`$ (Appendix [G](#paper-app-reserve)). Replacing it by a newly chosen exterior at each cutoff changes the experiment. Equation [(2.1)](#paper-eq-memory) applies to a linear step. It cannot be used unchanged to infer a nonlinear switching law.

#### A carrier test in which the exterior cannot switch the output

For the lateral shift $`V`$ of [[2]](#paper-bib-studies), let $`\Pi_C`$ select its reserve sector and $`X_j`$ be the orthonormal modes reaching the outlet after $`j`$ shifts. On the sector the captured coordinate is removed and the remaining coordinates shift one place. Pythagoras and iteration give

```math
\|\Pi_C x\|^2-\|\Pi_C V^n x\|^2
 =\sum_{j=0}^{n-1}|\langle X_j,x\rangle|^2 .
```

Every $`X_j`$ belongs to the sector. Adding $`u`$ with $`\Pi_C u=0`$ leaves every summand fixed. In particular $`X_j`$ alone is discharged on step $`j+1`$, even with a silent exterior. A long delay can therefore be obtained without any triggering. This negative control motivates the return with a separate inlet in Appendix [G](#paper-app-reserve).

**Lean** [Release sum](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ClockCharge.lean#L145-L159) · [Silent exterior](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ClockCharge.lean#L185-L188) · [Delayed pulse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ClockCharge.lean#L226-L248)

#### Static elimination and delayed return

For a free static boundary problem an omitted branch may have zero drop at the minimum. [Paper D1, Sections 2.1 and 10.2](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/D1/CNNA_Paper_D1_EN.tex) shows a branch that is invisible at zero parameter and visible in the common mode of a matrix pencil. In a discrete step with off-diagonal blocks $`B,C`$, even a zero initial exterior leaves a contribution $`BCx_0`$ at the second step. Here we retain the actual return.

### 2.3 · Preparation and phase

Our incoming data are real coordinates of a pair of modes. Complex coordinates are useful on specified rotation planes. The quarter turn $`J(x,y)=(-y,x)`$ obeys $`J^2=-I`$. On this plane $`cI+sJ`$ acts as multiplication by $`c+is`$. The two real coordinate readouts distinguish $`q`$ from $`Jq`$ in general. Declaring them equivalent up to a complex phase on this one line would discard that distinction. In the two-channel complex description below the channels are separate basis vectors, and a common phase leaves both weights invariant. No assertion about a complex structure commuting with every projection on $`\Omega`$ is needed.

<a name="paper-def-h1"></a>

One way of specifying the input (H1) uses a residual correlation. In a preparation space evolve $`X`$ by a unitary $`U_j`$, isolate two disjoint output bands with orthogonal projections $`Q_{j,d}`$, and pull them back. For an input cutoff $`B_j`$ put

```math
Y_{j,d}=U_j^*Q_{j,d}U_jX,\quad
 u_j=(I-B_j)Y_{j,0},\quad v_j=(I-B_j)Y_{j,1}.
```

Orthogonality of the bands implies $`\langle u_j,v_j\rangle=-\langle B_jY_{j,0},B_jY_{j,1}\rangle`$. Choosing the first residual as the oriented reference, calibrate

```math
q^{(j)}=4\big(\|u_j\|^2,\operatorname{Re}\langle u_j,v_j\rangle\big)^{\mathsf{T}}.
```

For the unit first-input preparation of [[1]](#paper-bib-log), the cutoff contains $`m=j+2`$ input modes and the evolution lasts $`m+n_j`$ steps. The supplied limits are $`q_*=(1,-1)^{\mathsf{T}}`$ if $`n_j=m^3`$, and zero if $`n_j=m`$. These are facts about that family. The projection identity alone gives neither limit. The calibration is a preparation prescription. The following calculations can instead start directly with $`q_*`$.

**Lean** [Prepared limit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Preload.lean#L46-L57) · [Fixed turn](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Preload.lean#L64-L70) · [Fixed deposit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Preload.lean#L72-L78)

<a name="paper-def-h2"></a>

### 2.4 · One packet and two contacts

For $`q_0\ne0`$ take the port motion (H2) to be

<a name="paper-eq-rot"></a>

```math
q_k=R^kq_0=(x_k,y_k)^{\mathsf{T}},\quad
 R=\begin{pmatrix}c&-s\\s&c\end{pmatrix},\qquad
 c=-\frac{3}{4},\quad s=\frac{\sqrt{7}}4,\quad
 \varphi=\arccos\frac{3}{4} .
\tag{2.2}
```

#### Calibration from a marked plane

For widths $`2,3`$ and path length one, [Paper A, Theorems 6 and 8](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/A/CNNA_Paper_A_EN.tex) gives the squared principal cosine $`1/8`$. [D1, §§9.1–9.2](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/D1/CNNA_Paper_D1_EN.tex#L850-L893) recovers it as $`(1/6)(1/2)(3/2)`$ from the limiting prefactor, current coefficient and normalized two-level trace. Fixing the order of reflections and the initial frame gives [(2.2)](#paper-eq-rot). The contrast in A compares two preparations at one analyser. Here the two doses come from one packet. The writer, its normalization and the conversion to marks remain separate choices.

<a name="paper-def-h3"></a>

Since $`c^2+s^2=1`$, the angle is $`\pi-\varphi`$ and the half squared norm $`T`$ of every packet is the same. A separate prepared marker (H3) with amplitude $`\mu_k=(-1)^k`$ records parity. The direct sum step $`R\oplus(-1)`$ cannot create the marker from an empty marker mode.

<a name="paper-def-h4"></a>

The writer (H4) takes $`(x_k,-y_k)`$. In the outgoing coordinates with the B sign restored its four consecutive rows are $`0,0,c^3q_k,-c q_k`$. The two nonzero rows are the early and late contacts. They occupy orthogonal ages. In the two-copy writer the accumulated squared norm in A increases by $`2(c^6+c^2)x_k^2`$ and likewise in B. Define the writer unit $`P`$ and early fraction $`\eta`$ by

```math
P=4(c^6+c^2)=3033/1024,\qquad \eta=\frac{c^4}{1+c^4}=\frac{81}{337}.
```

<a name="paper-def-h5"></a>

Dividing by $`P`$ gives the normalized doses (H5)

<a name="paper-eq-weights"></a>

```math
w_A(k)=x_k^2/2,\qquad w_B(k)=y_k^2/2,\qquad
 w_A(k)+w_B(k)=T.
\tag{2.3}
```

**Lean** [Conserved norm](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Trajectory.lean#L76-L78) · [Unmarked source](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/SyncRegister.lean#L182-L192) · [Two deposits](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/NullPair.lean#L32-L38)

**Which input does the register see?** For the benchmark $`q_0=(1,-1)^{\mathsf{T}}`$ set $`(c+is)^k=u_k+i\sqrt{7}\,v_k`$. Then

```math
q_k=(u_k+\sqrt{7}\,v_k,\sqrt{7}\,v_k-u_k)^{\mathsf{T}}.
```

For the pair $`(u_k,\sqrt{7}\,v_k)`$, [Paper F, §2](https://github.com/antaris82/CNNA-Research/blob/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a/CNNA_Paper_F_EN.tex) uses the sum and difference $`(x_k,-y_k)`$. Its difference is $`u_k-\sqrt{7}\,v_k=-y_k`$, exactly the input sign in H4. The restored port in E has the opposite second sign. The squared readings and hence both doses agree. In [D1, §9.4](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/D1/CNNA_Paper_D1_EN.tex#L940-L963) the input is $`((x_k+y_k)/2,(x_k-y_k)/2)=(\sqrt{7}\,v_k,u_k)`$. This exchange preserves the sum and reverses the difference. It identifies neither the physical feeders nor their histories.

The two deposits in arm $`i`$ are $`\eta w_i`$ and $`(1-\eta)w_i`$. In the single-copy field use twice its stored square to read the same dose. Appendix [B](#paper-app-stations) constructs the storage by shifts. A passive writer can start with the entire train encoded in its initial state. Section [4](#paper-sec-installation) removes this requirement.

With $`\psi_k=(x_k\vert A\rangle-y_k\vert B\rangle)/\sqrt{2T}`$, the ratio $`w_i/T`$ is $`\vert \langle i\vert \psi_k\rangle\vert ^2`$. For a real angle $`\theta_k`$ it is $`\cos^2\theta_k`$ or $`\sin^2\theta_k`$. In this apparatus *both* quantities are deposited. Sampling one alternative according to those ratios would already be a new rule.

<a name="paper-prop-one"></a>

#### Proposition 2.1 · Information available at one inlet

For either arm and $`z_j=w_i(k+j)`$ one has

```math
7T=8z_0-2z_1+8z_2 .
```

Two samples do not suffice in general. Errors of magnitude at most $`\delta`$ in the three readings change the reconstructed $`T`$ by at most $`18\delta/7`$.

**Proof.** The trace-free coordinates $`(x^2-y^2,2xy)`$ rotate through twice the angle in [(2.2)](#paper-eq-rot). The trace of that rotation is $`2(c^2-s^2)=1/4`$. Thus $`z_j-T/2`$ satisfies the second-order recurrence with coefficients $`1/4,-1`$. Rearrangement gives the identity, and the sum of the absolute coefficients gives the bound. The vectors $`(1,0)`$ and $`(1,2c/s)`$ give equal first A readings and opposite next A amplitudes, with different norms. Applying $`J`$ exchanges the arms. □

**Lean** [Three readings](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/SingleArm.lean#L182-L185) · [Two-reading ambiguity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/MinimalArm.lean#L73-L80)

The reading is retrospective. It does not choose the receiver's unit before the first arrival. If both regional weights are available, the missing sign of their cross term is recovered from the next B reading by squaring $`y_{k+1}=sx_k+cy_k`$,

```math
2cs\,(x_ky_k/2)=w_B(k+1)-s^2w_A(k)-c^2w_B(k).
```

<a name="paper-sec-counts"></a>

## 3 · When is there exactly one mark?

Define $`W_i(n)=\sum_{k<n}w_i(k)`$, with the sum starting at zero. There is a bounded endpoint correction to uniform accumulation. Put

```math
F_A(x,y)=\frac{s(y^2-x^2)+2cxy}{2\sqrt{7}},\qquad F_B=-F_A .
```

Expanding $`F_A(Rq)-F_A(q)`$ gives $`(x^2-y^2)/4=w_A-T/2`$. Summing this identity and its negative, we obtain

<a name="paper-eq-pot"></a>

```math
W_i(n)=nT/2+F_i(q_n)-F_i(q_0),\qquad |F_i(q_n)|\le T/\sqrt{7} .
\tag{3.1}
```

The bound follows by Cauchy–Schwarz since $`(y^2-x^2)^2+4x^2y^2=4T^2`$. Both arms therefore have the same long-run dose even when their individual deposits differ greatly.

**Lean** [Endpoint formula](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Primitive.lean#L96-L109) · [Uniform bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Band.lean#L54-L65)

<a name="paper-def-h6"></a>

### 3.1 · Local rule and global consequence

Choose fixed prices $`P_i>0`$ in normalized dose units, and initial credits $`0\le r_i^0<P_i`$. The counter (H6) subtracts as many units as possible at every contact. Thus its count at the start of block $`k`$, its count after the early contact and its block increment are

<a name="paper-eq-floor"></a>

```math
\begin{aligned}
N_i(k)&=\lfloor \frac{r_i^0+W_i(k)}{P_i}\rfloor,&
 N_i^e(k)&=\lfloor \frac{r_i^0+W_i(k)+\eta w_i(k)}{P_i}\rfloor,\\
 D_i(k)&=N_i(k+1)-N_i(k).&&
\end{aligned}
\tag{3.2}
```

Equivalently the remainder $`r_i=r_i^0+W_i-P_i N_i`$ lies in $`[0,P_i)`$ after every read. With $`P_i=T`$, the block recurrence is $`D_i(k)=\mathbf{1}_{\{r_i(k)+w_i(k)\ge T\}}`$ and $`r_i(k+1)=r_i(k)+w_i(k)-TD_i(k)`$. It uses only local data. Maximal subtraction is a constitutive assumption.

**Lean** [Forced update](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/IntrinsicCounter.lean#L173-L191) · [Contact ledger](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/IntrinsicCounter.lean#L304-L307)

<a name="paper-th-counts"></a>

#### Theorem 3.1 · Complementary counting

Start empty with $`P_A=P_B=T`$. Let $`w_A,w_B`$ be any nonnegative complementary deposits of sum $`T`$ in every block. If $`W_A(n)/T`$ is nonintegral for every $`n\ge1`$, the first block is empty and every later block contains exactly one mark. For $`q_0=\lambda q_*`$, $`\lambda\ne0`$, the rotation [(2.2)](#paper-eq-rot) satisfies this condition. Its early contacts also avoid all thresholds.

**Proof.** The two endpoint arguments of the floor sum to $`n`$. When one is nonintegral so is the other, and their fractional parts sum to one. Hence $`N_A(n)+N_B(n)=n-1`$ for $`n\ge1`$. The counts start at zero and cannot decrease. Taking differences proves the first assertion.

For the specified input the initial angle is $`-\pi/4`$ modulo $`\pi`$. Doubling the angle and summing the resulting sine progression gives

<a name="paper-eq-ideal"></a>

```math
\frac{w_A(k)}{T}=\frac{1-\sin(2k\varphi)}2,\qquad
 \frac{W_{A,B}(n)}{T}=\frac{n}{2}\pm d_n,\quad
 d_n=\frac{\cos((2n-1)\varphi)-\cos\varphi}{\sqrt{7}}.
\tag{3.3}
```

Indeed, $`d_0=0`$ and $`d_{k+1}-d_k=-\sin(2k\varphi)/2`$. If $`\varphi/\pi`$ were rational, $`2\cos\varphi`$ would be a rational algebraic integer, being the sum of a root of unity and its inverse. But $`3/2`$ is not an integer. It follows that $`d_n=0`$ only for $`n=0,1`$. Each $`d_n`$ belongs to $`\sqrt{7}\,\mathbb{Q}`$ by angle addition. Thus the endpoints for $`n\ge2`$ are irrational and at $`n=1`$ both are $`1/2`$. An early reading divided by $`T`$ has rational part $`(k+\eta)/2`$, which is never an integer. This proves the claim even if its irrational part vanishes. □

**Lean** [No ties](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ContactMargin.lean#L128-L146) · [Total after startup](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L153-L167) · [Calibrated sequence](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Latency.lean#L21-L29)

| Block | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A |   |   |   | ● | ● |   |   | ● | ■ |   |   |
| B |   | ■ | ■ |   |   | ■ | ■ |   |   | ■ | ■ |

| Block | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | ● | ■ | ■ |   |   | ■ | ■ |   |   | ■ |
| B |   |   |   | ● | ● |   |   | ● | ● |   |

**Figure 2.** The first 21 blocks at $`q_*`$. Circles denote early marks and squares late marks. In the typeset figure, horizontal displacement within a block indicates order. Block zero deposits $`1/2`$ in each register.

#### Where the timing enters

In A, $`W_A(3)=3/2-15\sqrt{7}/64`$ and $`w_A(3)=1/2+45\sqrt{7}/256`$. Hence

```math
W_A(3)<1<W_A(3)+\eta w_A(3)<W_A(4)<2 .
```

Maximality forces the mark at the early contact. If the remainder may reach two units during a block, the mark can be deferred to the late contact without changing either endpoint. Similarly, a stored history that retains all its weight does not itself pay for an additional independent output. Subtraction in [(3.2)](#paper-eq-floor) is bookkeeping until a transfer law has been given.

**Lean** [Early or deferred](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/ContactDynamics.lean#L353-L354) · [Stored weight](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/ContactDynamics.lean#L40-L50)

### 3.2 · Which assumptions can be removed?

The mean from [(3.1)](#paper-eq-pot) implies that eventual exclusivity requires $`T/P_A+T/P_B=2`$. This condition on reciprocal prices is insufficient. Appendix [A](#paper-app-arithmetic) proves that for this orbit and empty registers, eventual exclusivity actually forces $`P_A=P_B=T`$. For example, at $`P_A=P_B=2T`$ even the second block is empty since $`W_{A,B}(2)/T=1\mp3\sqrt{7}/16`$. Asking only for no double marks is weaker. With $`P_A=2T`$ and $`P_B=3T`$ one retains every second A mark and every third B mark of the equal-price train. Double marks are still absent and the total rate is $`5/12`$.

**Lean** [Reciprocal sum](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Drift.lean#L142-L164) · [Unequal prices](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Thinning.lean#L95-L100)

For any finite horizon $`N`$, let $`\Delta_N`$ be the minimum distance to an integer over the normalized early and late readings of both arms, omitting the initial empty state. Then $`\Delta_N>0`$. Perturbations smaller than $`\Delta_N`$ in these cumulative arguments preserve every floor. The corresponding remainder changes by exactly the perturbation in price units. In particular H1 with $`q^{(j)}\to q_*`$ and $`P_i^{(j)}\to1`$ gives the benchmark decisions for all sufficiently large $`j`$ at each fixed $`N`$. The order of quantifiers is

```math
\forall N\ \exists j_0(N)\ \forall j\ge j_0(N).
```

Even endpoints approach integers arbitrarily closely by irrational rotation. The proof gives no uniform margin. Appendix [A](#paper-app-arithmetic) exhibits both the drift failure and the dependence on the two initial credits.

**Lean** [Finite contact stability](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/ContactLimit.lean#L71-L80) · [Order of limits](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/LocalApparatus.lean#L40-L62)

The early transfer is an additional specification. Preserving both block endpoints alone leaves the split between the early and late rows undetermined. Keep the same source, flight correction, order of contacts and charge budget when comparing the settled checkpoints below.

<a name="paper-sec-installation"></a>

## 4 · A finite apparatus with two local receivers

We now ask for the marks of Fig. 2 in the state of a running device. We keep $`q_*`$ and hence $`T=1`$. It is useful to build a single receiver first. This exposes where the energy for its display enters and why a finite time budget matters.

### 4.1 · From dose to a completed cell

Each receiver contains ready cells. In a single cell let $`r`$ be ready, $`h`$ armed and $`d_j`$ the record of age $`j\ge1`$. The vectors are orthogonal with squared norm two. The full age chain extends backwards through $`h`$ by unused input modes. A bilateral release shift $`U`$ takes $`h`$ to $`d_1`$, shifts older records and fixes $`r`$ (see Appendix [C](#paper-app-receiver) for its extension). A projection $`Q`$ kills $`r,h`$ and maps the $`d_j`$ to an orthonormal family. The lamp reading of $`v`$ is $`\ell(v)=\Vert Qv\Vert ^2`$. It ranges from zero to one on the live span of ready and record vectors of squared norm two.

<a name="paper-def-h10"></a>

With $`0\le z\le1`$ reflect in the hyperplane normal to $`\sqrt z\,r-\sqrt{2-z}\,h`$ and then apply $`U`$ (H10). The normal has squared norm four, so on a fresh cell the output is

```math
F_zr=(1-z)r+\sqrt{z(2-z)}\,d_1,\qquad f(z)=\ell(F_zr)=1-(1-z)^2 .
```

A completed cell has $`\ell=1`$. The reflected component came from the initially loaded cell. Holding $`z`$ fixed preserves pairings. Choosing $`z`$ as a function of each run's input state preserves the norm of each run, but can change the pairing between two runs.

<a name="paper-def-h11"></a>

In H11 use one fresh cell per arm at every receiver tick. Let $`W`$ be the cumulative dose at that inlet before the new increment $`d`$. Let $`M`$ be the sum of all existing lamp readings there. The rule is

<a name="paper-eq-fresh"></a>

```math
u=W+d-M-1,\qquad z=\min(1,\max(0,gu)),\qquad M^+=M+f(z).
\tag{4.1}
```

**Lean** [Fresh reading](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/DotPartialLamp.lean#L57-L66) · [Mass update](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/DotFractionTape.lean#L52-L59)

Old cells only age. Thus the receiver uses an excess relative to its own record. No integer part enters its update. The gain $`g`$ acts on normalized dose, so that $`g=KP`$ for gain $`K`$ on the writer's squared norm.

<a name="paper-lem-match"></a>

#### Lemma 4.1 · Finite matching

For any finite benchmark train a single finite gain gives exactly the H6 early and late counts as full H11 releases in both arms.

**Proof.** Induct from $`W=M=0`$ and suppose $`M`$ is the previous count. Each increment is at most one. If the floor stays fixed, $`u\le0`$. If it increases, $`u`$ equals the new fractional part and is strictly positive by Theorem [3.1](#paper-th-counts). Choose $`g`$ at least the largest reciprocal of these positive excesses on the finite list, or one if the list is empty. Then $`z`$ is zero or one in exactly the required cases. □

**Lean** [One gain for the horizon](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/UniformGain.lean#L86-L91) · [Both contacts](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/ActiveBlocks.lean#L132-L134)

For fixed finite $`g\ge1`$, $`0\le W-M\le1`$ by [(4.1)](#paper-eq-fresh). The projected mass tracks the dose with bounded error. Yet arbitrarily late blocks occur at bounded gaps with *every* fresh reading uniformly below one (Proposition [C.2](#paper-prop-receivergap)). A large accumulated mass need not consist of complete records.

<a name="paper-def-h12"></a>

### 4.2 · Why finishing old cells can produce too many marks

In H12 let every old cell also undergo a new contact with $`z=\min(1,\kappa\ell)`$, using its own pre-update reading. Its remaining ready fraction is $`1-\ell`$. The new age-one component is orthogonal after projection to all the shifted records. Thus

<a name="paper-eq-renew"></a>

```math
H(\ell)=1-(1-\ell)(1-\kappa\ell)_+^2,\qquad x_+=\max(x,0).
\tag{4.2}
```

For $`\kappa=1`$ this gives $`\Phi(\ell)=1-(1-\ell)^3`$. A partial cell approaches one but never reaches it in finite time. For $`\kappa>1`$ an unsaturated positive reading grows by at least the factor $`\kappa`$ until it completes.

The difficulty is that another cell can start during this growth. In block three of Fig. 2, take $`g=\kappa=2`$. The early start in A contributes a mass $`m`$ strictly between $`1/4`$ and $`1/2`$. At the late contact $`2(W_A(4)-1-m)>1/2`$. A second cell starts. Both eventually complete despite $`W_A(4)<2`$. Appendix [D](#paper-app-service) proves the inequalities and a persistent surplus result. A rule for what to admit next is part of the detector.

**Lean** [Renewal](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/RegrowthEnd.lean#L39-L46) · [Cubic case](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/RegrowthEnd.lean#L103-L109) · [Eventual completion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/RegrowthEnd.lean#L84-L101)

<a name="paper-def-h13"></a>

H13 holds the next sample until settlement. When a cell starts with excess $`u\in(0,1)`$, $`f(\min(1,gu))\ge u`$ for $`g\ge1`$. At unchanged dose this leaves no positive fresh excess. Old readings can only rise. For $`\kappa>1`$ the first cell therefore finishes alone. Induction recovers the floors. Equivalently a source can insert silence sufficient for the slower arm at each contact. The two procedures cost time. For fixed $`g\ge1,\kappa>1`$ the least constant pause after every benchmark contact that settles both arms through $`N`$ blocks grows as $`\log N`$ (Proposition [D.3](#paper-prop-waitinglaw)).

### 4.3 · Closing the path from the source

An apparatus that accepts a prewritten train could already contain the answer in its initial directions. Instead load $`n`$ equal pairs $`-q_*`$ and a matched bank. A delivery rotates the waiting inputs and acts by a fixed orthogonal collision on the bank and the first input. In the rotating frame the bank obeys $`x^+=a x+bq_*`$ with $`0<a<1`$, $`a^2+b^2=1`$. Its fixed point $`x=(1+a)q_*/b`$ gives outgoing pair $`R^kq_*`$ on delivery $`k`$ (H14).

An independent pilot rotates at each turn (H15). If its present second coordinate is $`h_t`$, set $`s_t=h_t h_{t+1}`$, using the known rotation to compute the second factor from the present state. With $`f_t=\min(1,\max(0,K_s s_t))`$ and $`d_t=f_t(2-f_t)`$, the source step interpolates between waiting and delivery. A partial interpolation of a vector $`X`$ and its orthogonal update $`UX`$ loses $`d_t(1-d_t)\Vert UX-X\Vert ^2`$ of squared norm. Hence exact balance on the matched train for $`K_s>0`$ requires saturation at every positive $`s_t`$. Finitely many turns permit this choice. No finite $`K_s`$ works for all turns.

In H16 the completed pilot tape schedules a second run. H17 replaces the tape by cyclic slots, two delay lines, the field, its inlets and the supplied H12 arrays, all in the same state. At each update the returning slot drives emission. The lines release the two signed rows, the field advances, and each tap transfers its arriving component into protected storage. The next update uses this depleted field. The tapped doses drive the two local arrays. A third, outgoing sector takes the remainder of the source transfer. Appendix [E](#paper-app-source) gives the map and its balance.

<a name="paper-th-installation"></a>

#### Theorem 4.2 · Finite installation

For each $`N\ge1`$ there is an H17 initial state and one time-independent update giving $`N`$ benchmark packets and the H6 counts at the two receivers' respective settled checkpoints. All supplies are finite and the total squared norm is conserved. One may fix $`g\ge1,\ \kappa>1`$ and choose a sufficient spacing, or omit the extra spacing and choose a sufficiently large receiver gain. Both constructions require a pilot gain chosen for the horizon.

**Proof.** Write $`\nu=\varphi/\pi`$. Pilot positives occur when the interval $`(t\nu,(t+1)\nu)`$ contains an integer, since $`h_t=(-1)^{t+1}\sin(t\varphi)`$. They have indices $`t_k=\lfloor (k+1)/\nu\rfloor`$, with gaps four or five. Take $`n=t_{N-1}+1`$ turns and saturate all those positives. Withdrawal clears the emitted head. Thus every selected turn sees the next matched input, with no delivery on other turns.

Choose an integer pause $`E`$ at least as large as the longest settling requirement in either arm, or use Lemma [4.1](#paper-lem-match) and $`E=0`$. Let $`m=\lceil(4+2E)/4\rceil`$ updates per turn. Transfer $`k`$ occurs at $`e_k=m(t_k+1)`$. The two line outputs at $`e_k+2`$ and $`e_k+3+E`$ are separated by $`1+E`$ updates. The next early output is at least $`4m-1-E\ge 3+E`$ updates after the late one. Propagation adds a fixed $`a_i`$ to both dates in arm $`i`$. The receiver therefore sees the prescribed deposits with sufficient silence. Supply cells through both final checkpoints. The induction above gives the counts. The norm identity follows by adding the binary source balance, the orthogonal split into the two lines and the outgoing sector, and the norm-preserving receiver contacts, as detailed in Appendix [E](#paper-app-source). □

**Lean · archive** [Spaced installation](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Live14Experiment.lean#L119-L128) · [Direct operation](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Live14Direct.lean#L57-L68) · [Balance](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Live14Omega.lean#L142-L144)

<a name="paper-par-record"></a>

#### One record in a full run

For $`6\,000`$ packets, $`n=26\,081`$, $`K_s=67\,999`$, $`g=\kappa=2`$, $`E=7`$ and delays $`(10,110)`$, the A mark in block three has four dates. The source transfers at update 90, injects at 92, the A inlet receives at 102 and the cell completes at 104. There are $`2\,999`$ completed A cells and $`3\,000`$ completed B cells. Of these $`5\,999`$ completions, $`5\,183`$ occur after their contact. Removing the divider at the same receiver gain leaves A unsettled at update 31. Increasing the receiver gain to $`100\,000`$ allows direct service in this run. These are finite calculations [[1]](#paper-bib-log).

#### Two readings of time

The number of receiver updates measures elapsed operation, including silence. The sum of the two normalized inlet doses at separately flight-corrected packet endpoints measures delivered packet number. It pauses between deliveries. An independently timed return echo over $`2a_i`$ updates calibrates a common conversion. For two early tags separated by $`\ell`$ ranks, a source with $`m`$ slots predicts

```math
\frac{\Delta T}{T_{\mathrm{echo}}}=\frac{m(t_{k+\ell}-t_k)}{2a_i}.
```

At lag $`100`$ the gap is $`434`$ or $`435`$ pilot turns, hence $`2170`$ or $`2175`$ updates for $`m=5`$. The test concerns identified tags. Completion may occur later. No absolute duration or physical click is inferred (Appendix [E.5](#paper-sec-echo)).

**Lean · archive** [Echo scale](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Link13Scale.lean#L54-L63) · [Corrected pair](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Clock.lean#L91-L96)

<a name="paper-sec-coherence"></a>

## 5 · A coherent receiver and an independent reserve

Can the state-dependent step be obtained by giving a fixed unitary more space? We separate the storage of a signal, the copying of a record and the discharge of a preloaded element.

### 5.1 · Storage and the cost in contrast

Route an arriving signed pair $`(a,b)`$ to a common port at compensated ages. A swap with two blank sectors removes the pair from the field (H19). Use half the original cell pairing for the joint norm, so $`r,d_j`$ have unit norm. The lamp retains its original calibration. On live cells it equals the squared norm off the ready line in this new convention. The extracted state is $`(a\vert 0\rangle+b\vert 1\rangle)r`$. Apply the same unitary $`F_0\oplus F_{1/4}`$ at each internal contact. With $`\rho=3/4`$ the excited sector maps $`r`$ to $`\rho r+s d_1`$, and both sectors advance old records by one age. Induction gives

```math
\psi_t=a|0\rangle r+b|1\rangle v_t,\qquad
 v_t=\rho^t r+s\sum_{j=1}^t\rho^{t-j}d_j .
```

Orthogonality gives a recorded weight $`L_t=b^2(1-\rho^{2t})`$. The reduced signal has Gram matrix

```math
G_t=\begin{pmatrix}a^2&ab\rho^t\\ ab\rho^t&b^2\end{pmatrix},
 \qquad \det G_t=a^2 L_t .
```

For a separate normalized calibration pair $`(a,b)=(c,s)`$ the initially dark recombination has amplitude $`cs(v_t-r)`$, hence weight $`63(1-\rho^t)/128`$. The incoming H17 rows have squared norms $`0,2c^6,2c^2`$ and need not equal this test pair. Inverting the contacts restores exact darkness. This is effective decoherence for the specified reduction.

**Lean · archive** [Gram determinant](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Balance.lean#L71-L77) · [Dark port](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Fringe.lean#L64-L69) · [Erasure](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Fringe.lean#L71-L75)

Couple a blank bit to the projection off the ready line, then pass the bit value to $`M-1`$ neighbours by reversible controlled flips. Only the all-zero and all-one strings occur. Every positive marker and every pair of positive markers has weight $`L_t`$. The sum is $`M L_t`$. This is a redundancy gain. A budget obtained by assigning weight two to each blank and one to each written marker starts at $`2M(a^2+b^2)`$. It vanishes when the arriving pair vanishes.

### 5.2 · The limit of the cubic construction

Write $`S_t=1-\rho^{2t}`$. Tripling the contact time gives $`S_{3t}=\Phi(S_t)`$. For $`0<b^2<1`$ and $`t\ge1`$ it gives $`L_{3t}<\Phi(L_t)`$ since $`\Phi(x)/x=1+(1-x)+(1-x)^2`$ is strictly decreasing. Two extra matched control factors can reproduce the cubic weight (H18). They carry information that is absent from an identically prepared ancillary system.

**Lean · archive** [Tripled time](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Triple.lean#L79-L93) · [Prepared controls](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15Observable.lean#L51-L54)

Indeed, remove the original control and compare two normalized cell states of overlap $`\alpha=\sqrt{1-\ell}`$. Tensor each cell with the same unit auxiliary vector, allowing arbitrary correlations among its internal factors. A common unitary preserves the overlap. If $`p_0,p`$ are the respective readings of one effect, split the pairing using the effect and its complement and apply Cauchy–Schwarz twice. Then

```math
\alpha\le\sqrt{p_0p}+\sqrt{(1-p_0)(1-p)} .
```

Exact darkness $`p_0=0`$ forces $`p\le\ell`$. For $`p\ge\Phi(\ell)`$ the least $`p_0`$ is about $`0.160758`$ at $`\ell=7/16`$ and $`0.150408`$ at $`\ell=3/4`$ (Appendix [F](#paper-app-unitary)). These are lower bounds on effect readings. They have no units of counts per second.

**Lean · archive** [Exact darkness](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16LLoad.lean#L104-L113) · [Ready cost](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16LCubic.lean#L56-L64) · [Attainment](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16LCubic.lean#L80-L97)

### 5.3 · What an independent charge changes

In a separate construction on $`\Omega`$ [[2]](#paper-bib-studies), a charge $`r_0`$ and reference $`u_0`$ are present even without an inlet pulse. The step rotates a charged mode into a return bank through an angle $`2\arctan(u_0 i)`$ determined by the current inlet amplitude $`i`$. The silent state is fixed. A single pulse $`t`$ transfers

```math
r_0^2\frac{4u_0^2t^2}{(1+u_0^2t^2)^2}
```

out of the charge, reaching full transfer at $`u_0t=1`$. The formula is the squared sine of the stipulated angle times $`r_0^2`$. The nontrivial further assertion is that the active bank radiates the transferred norm into protected outgoing ages, even with arbitrarily deep inlet modes available. Appendix [G](#paper-app-reserve) proves the limit and the corresponding restriction for a common isometry.

Three hypotheses do different work here. The preload pays the additional norm. The selected dependence of the angle on the inlet makes the silent preparation stationary. The outgoing shift protects the result. For $`r_0\ne0`$, at full transfer the pairing with the silent state changes by $`r_0^2`$, which excludes this very law as a common linear isometry on those inputs. A stationary silent state by itself gives no lifetime against fluctuations. Neither a thermodynamic metastability law nor conversion of the norm debit into physical work has been derived. The H17 completion count, the H19 projection and this outgoing energy budget remain distinct observables.

**Lean** [Emitted weight](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveDischarge.lean#L144-L152) · [Pairing loss](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/ContactBoundary.lean#L66-L77)

#### A second contact from the same preparation

In a candidate extension of the model in Appendix [G](#paper-app-reserve), the bare return leaves a spare lane blank. A reversible write to a disjoint sibling lane keeps each signed output readable at increasing age in a fixed region. A fixed swap from a preloaded donor supplies a second operation. Both inlet slots, reserve and donor are prepared together. The same step runs throughout. Its silent control with equal reserve and donor stays fixed. The construction ([CL-313](#paper-app-clmap), [CL-328](#paper-app-clmap), [CL-329](#paper-app-clmap)) leaves contact selection and indefinite recovery open.

**Lean** [Bare return](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/FixedRadiativeRecord.lean#L66-L68) · [Age record](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/SiblingCapture.lean#L174-L184) · [Reloaded record](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/DonorReload.lean#L123-L133)

#### What does a threshold crossing identify?

Fix the pilot, the entire signed inlet with pulses $`(+1,-1)`$ and the total squared norm $`2\beta^2+3`$. Use the coefficients of [(G.1)](#paper-eq-bankreturn) with $`\alpha>0`$ and $`0<\beta^2<1`$. Put amplitude $`\beta`$ in the donor in one preparation and in a passive mode in the other. The donor amplitude is then $`d=\beta`$ or $`d=0`$. Both first debits equal $`\beta^2`$. At the second contact the reserve goes from $`d`$ to $`-\beta^3`$. Before the next return and swap, the signed output and reserve debit are

```math
f_2(d)=-\alpha\beta d-\beta^4-\alpha,\qquad
 \Delta E_2(d)=d^2-\beta^6 .
```

**Lean** [Signed output](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/TwoCycle.lean#L131-L135) · [Reserve debit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/TwoCycle.lean#L137-L142) · [Stored amplitude](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/TwoCycle.lean#L153-L157)

The outputs differ by $`f_2(\beta)-f_2(0)=-\alpha\beta^2`$. Both pass the same test $`f_2(d)^2>\alpha^2/2`$, yet $`\Delta E_2(\beta)>0`$ and $`\Delta E_2(0)<0`$. Neither reserve ends at zero. Call a write *funded* when it passes the test and its debit is positive. The two successive funded outcomes are $`(1,1)`$ and $`(1,0)`$. Thus total energy, pilot and inlet alone cannot determine the second funded outcome. A decoder given the signed output has additional information (partial studies [CL-327](#paper-app-clmap) and [CL-331](#paper-app-clmap)).

**Lean · CL-327** [Funded rotation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/9382bbf47798449e8beb9ac331cde739/src/SecondContactBank.lean#L32-L48) · [Nonzero residual](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/9382bbf47798449e8beb9ac331cde739/src/SecondContactBank.lean#L50-L63)

**Lean · CL-331** [Equal energy](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L60-L63) · [Opposite signs](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L119-L132) · [Second write](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedIdentifiability.lean#L55-L60)

**Lean · CL-331** [Common threshold](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedWitness.lean#L147-L166) · [Same inlet](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L89-L92) · [Both ranks](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedTwoRanks.lean#L47-L52) · [Decoder limit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedIdentifiability.lean#L68-L76)

#### The local energy account

At this contact the signed loss of local graph energy in the reserve equals the gain in the bank. For the full return and donor step, [CL-332](#paper-app-clmap) supplies a counterexample to conservation of that proposed graph energy. Conserved quadratic forms also allow different pilot weights. A material work calibration would require an additional law.

**Lean** [Local transfer](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergyExchange.lean#L54-L61) · [Global counterexample](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergySwap.lean#L82-L86) · [Pilot weight](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergySwap.lean#L125-L126)

On a fixed finite window the difference of two runs is bounded by the initial distance plus twice the second initial norm times the sum of absolute differences in the pilot–inlet products ([CL-330](#paper-app-clmap)). Take each sequence of reductions from a fixed full preparation. Passing to an unbounded horizon would require uniform control of this error.

**Lean** [Finite horizon](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/StabilityOrbit.lean#L80-L95) · [Donor step](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/StabilityReload.lean#L54-L70)

<a name="paper-sec-experiment"></a>

## 6 · Comparison with the heralded experiment

### 6.1 · The first test uses a fixed splitter

Replace the rotation by the constant split $`w_A=w_B=T/2`$. Let each H6 arm have price $`T`$ and arbitrary fixed starting credit $`r_i^0`$. In each arm separately

```math
N_i(k)=\lfloor k/2+r_i^0/T\rfloor,\qquad N_i(k+2)-N_i(k)=1 .
```

Thus $`D_i(k)`$ alternates between zero and one. A credit below $`T/2`$ gives the opposite parity to a credit at or above $`T/2`$. Equal empty registers alternate $`00,11`$, whereas opposite parities alternate $`10,01`$. Splitter symmetry supplies no reason to choose opposite credits.

<a name="paper-prop-test"></a>

#### Proposition 6.1 · Adjacent updates

For a fixed balanced split, suppose each observed response is a retained H6 mark on its original update, with no additions or reassignments. For either channel and any loss pattern the observed indicators satisfy

```math
X_{i,k} X_{i,k+1}=0 .
```

**Proof.** The indicators obey $`0\le X_{i,k}\le D_i(k)`$, and one of the two consecutive marks vanishes. □

**Lean · archive** [Initial credit](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/static/StaticPreload.lean#L52-L75) · [Alternation](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/static/StaticPreload.lean#L87-L93) · [Empty registers](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/static/StaticControl.lean#L134-L141)

One verified same-arm pair on consecutive updates would exclude that observation model. To test it, retain the original update index, herald flag, both detector timestamps, live gates and reset flags. Include empty and double outcomes. Count pairs separately within uninterrupted runs. A gap of unknown length cannot be closed by renumbering. Background, afterpulses or output reassignment can create pairs. Dead time can suppress them even in a source of independent trials. A null result without a recovery control would consequently be ambiguous.

### 6.2 · What the published counts measure

Guerreiro et al. [[3, Fig. 2 and Table I]](#paper-bib-g) used an 810 nm herald to tag the other member of a pair at 1550 nm. The latter encountered a fibre splitter. The two signal detectors were about 10 m apart. Moving a 10 m fibre delay changed the relative arrival times. A coincidence window of 1 ns belonged to the measurement protocol. No port scan of the form [(2.2)](#paper-eq-rot) was imposed.

For a herald at $`t_j^H`$ let $`I_i(t_j^H)`$ be the assigned delay-corrected window and $`\mathcal{N}_i(I)`$ the number of registered clicks in $`I`$. Set

```math
X_{i,j}=\mathbf{1}_{\{\mathcal{N}_i(I_i(t_j^H))>0\}},\qquad
 \widehat p_{11}=\frac1{N_H}\sum_{j=1}^{N_H} X_{A,j}X_{B,j}.
```

A sampling protocol must say which herald receives a click if windows overlap. Identifying this $`j`$ with the $`k`$ of Proposition [6.1](#paper-prop-test) requires knowing which physical arrivals advance both counters. In particular a registered herald and a full pilot flag in H17 are different observables.

| Acquisition | A with herald | B with herald | Both with herald |
| --- | --- | --- | --- |
| Spacelike | $`94\,800/5\,570\,000`$ | $`63\,800/5\,860\,000`$ | $`4/17\,145\,000`$ |
| Timelike | $`99\,000/6\,130\,000`$ | $`62\,200/6\,100\,000`$ | $`4/18\,345\,000`$ |

**Table 1.** Central count ratios from [[3, Table I]](#paper-bib-g). The three denominators in each row refer to separate acquisitions. The reported triple count is $`4\pm2`$ for each configuration.

The reported triple probabilities are $`(2.3\pm1.2)10^{-7}`$ and $`(2.2\pm1.1)10^{-7}`$. Forming $`\widehat\alpha=\widehat p_{11}/(\widehat p_A\widehat p_B)`$ from the count ratios gives respectively $`0.001259`$ and $`0.001324`$. Using the printed rates $`0.01703,0.01090`$ for the first two fractions gives $`0.001257`$ in the first case. These are ratios calculated here. Combining acquisitions assumes comparable rates. Under that assumption the inferred empty fractions $`1-p_A-p_B+p_{11}`$ are about $`0.972`$ and $`0.974`$. The ideal rotating train has no empty active blocks. Directly identifying its marks with the raw observations therefore fails.

Even after independent output thinning with constant efficiencies, the fixed splitter and equal credits would give normalized coincidence $`2`$. Indeed half the updates contain both marks and half neither, whereas the product of the mark frequencies is $`1/4`$. The retention factors cancel in the ratio. This particular assignment already disagrees strongly with the observed suppression. Opposite parities give zero, but require a different preparation and a model of accidental coincidences.

#### Four observed triples

For the spacelike acquisition, the displaced-bin probability $`p_N=(9.0\pm1.3)10^{-6}`$ leads to the different-pair estimate $`p_N(p_A+p_B)\simeq2.51\,10^{-7}`$, about $`4.31`$ triples. Equation (3) of [[3]](#paper-bib-g) reports $`(2.5\pm2.6)10^{-7}`$. Independent first-order propagation of the printed errors gives

```math
\big((p_A+p_B)^2\sigma_N^2+p_N^2(\sigma_A^2+\sigma_B^2)\big)^{1/2}
 \simeq0.36\,10^{-7}.
```

That assumption does not reproduce the quoted uncertainty. We retain the published estimate and subtract nothing. Four triples neither identify nor exclude a same-pair component. The histograms also omit the ordered update stream required for the adjacent-pair test. The arm-local arithmetic in H6 establishes no spacetime locality result for the physical experiment. Its anticoincidence is not a Bell test.

### 6.3 · When missing heralds change the prediction

Suppose every preparation advances the counters, but only a fraction of heralds is seen. If heralds are retained independently with probability $`h>0`$, the gap to the next retained index has law $`h(1-h)^{m-1}`$, $`m\ge1`$. The sum over even $`m`$ is $`(1-h)/(2-h)`$. With uniform initial parity and independent output retention, the expected adjacent AA count among $`N`$ *renumbered* trials is therefore

```math
(N-1)p_A^2\,\frac{2(1-h)}{2-h}.
```

For an even gap both marks are present with probability $`1/2`$ before thinning, twice the product of the marginal mark frequencies. For odd gaps the product vanishes.

Under independent Bernoulli trials the corresponding mean is $`(N-1)p_A^2`$. Consecutive pair indicators share one trial, giving covariance $`p_A^3(1-p_A)`$. Nonoverlapping pairs are independent. The variance of the count under this comparison is

```math
(N-1)p_A^2(1-p_A^2)+2(N-2)p_A^3(1-p_A).
```

Using $`N=17\,145\,000`$, $`p_A=0.01703`$ and $`h=0.56`$ gives means $`3\,039`$ and $`4\,972`$, separated by $`26.98`$ standard deviations of the independent model. This is a planning example. It borrows a marginal from another run and uses the approximate herald detector efficiency as a hypothetical retention probability. Actual retention relative to counter updates and the actual AA count are unknown.

### 6.4 · A second experiment would rotate the input

For the rotating benchmark define, starting after the empty block,

```math
C_\ell=\lim_{M\to\infty}\frac{1}{M}\sum_{k=1}^M D_B(k)D_A(k+\ell),
 \qquad G_{BA}(\ell)=\frac{C_\ell}{(1/2)(1/2)}.
```

We use the same normalized joint frequency for comparison processes. Independent, constant output thinning preserves the limiting ratio. Appendix [A](#paper-app-arithmetic) computes the arc lengths for H6 and Appendix [H](#paper-app-extensions) treats missing indices.

| Preparation and rule | $`G_{BA}(0)`$ | $`G_{BA}(1)`$ | $`G_{BA}(2)`$ |
| --- | --- | --- | --- |
| Fixed split, H6, equal credits | 2 | 0 | 2 |
| Fixed split, H6, opposite parities | 0 | 2 | 0 |
| Fixed split, independent single excitations | 0 | 1 | 1 |
| Rotating weights, independent single excitations | 0 | $`15/16`$ | $`95/64`$ |
| Rotating weights, H6 | 0 | $`0.9282`$ | $`1.8324`$ |

In the fourth row, make an independent choice in each block with probabilities $`w_i(k)/T`$. At positive lags the average of $`(1+\sin(2k\varphi))(1-\sin(2(k+\ell)\varphi))`$ is $`1-\tfrac{1}{2}\cos(2\ell\varphi)`$. At lag zero each trial has just one excitation. The rotating H6 rule also forbids four consecutive marks in one arm. The four-block dose is at most $`2+2/\sqrt{7}<3`$ by cancelling the common endpoint in [(3.1)](#paper-eq-pot). The opening credit is below one. Consequently any seven successive active labels contain transitions in both directions. Otherwise there could be at most three of one label followed by at most three of the other. These predictions have no counterpart in H19 without an additional event rule.

**Lean** [Ordered pair](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagExperiment.lean#L76-L78) · [Run length](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Latency.lean#L46-L60) · [Transitions](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Latency.lean#L87-L94)

#### The full table of adjacent marks

On the rotating train after startup, put $`A_k=D_A(k)`$ and $`B_k=1-A_k`$. On unfiltered original indices $`a,\ldots,b`$, cancellation gives

```math
\sum_{k=a}^{b-1}(B_k A_{k+1}-A_k B_{k+1})=A_b-A_a .
```

Thus the two change counts differ by at most one. Since both limiting marginals are $`1/2`$, the table of joint frequencies in row and column order A, B is

```math
\begin{pmatrix}1/2-C_1&C_1\\ C_1&1/2-C_1\end{pmatrix},
 \qquad C_1\simeq0.232059 .
```

Each row sums to $`1/2`$. This gives no Markov assumption. The empty initial rank affects at most one pair. For a finite H17 installation, compare only settled pairs covered by its schedule at flight-corrected checkpoints. The limit concerns the ideal train (partial study [CL-331](#paper-app-clmap)). Deleting intermediate indices and renumbering changes the question.

**Lean · CL-331** [Boundary term](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L93-L104) · [Pair law](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L142-L143) · [Initial rank](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17OriginalTable.lean#L137-L138) · [Finite transfer](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17SerialLaw.lean#L66-L73)

#### Comparable measurements

Conditional state preparation can depend on the herald detector itself [[6]](#paper-bib-da). A herald can drive an optical switch [[7]](#paper-bib-bo), acceptance can depend on both detectors being ready [[8]](#paper-bib-br), and a storage cavity can retime the packet [[9]](#paper-bib-ka). These are distinct ways to change the correspondence between preparation and record. Shafi et al. [[10, Sec. 3.4.2, Fig. 8]](#paper-bib-shafi) examine lags in sequences of $`10^7`$ output bits. For visibilities of $`100\%`$, $`90\%`$ and $`50\%`$ the reported standard deviations of the raw autocorrelation coefficients across bit lags are $`0.002684`$, $`0.003586`$ and $`0.03340`$, respectively. A test of Proposition [6.1](#paper-prop-test) needs a map from those bits to the original updates, including discarded trials.

<a name="paper-sec-response"></a>

## 7 · One instrument and the response principle

Neumaier and Stör [[4, Secs. 4.2–4.5]](#paper-bib-ns) distinguish two problems. MI1 asks for a localized physical event, such as a steep rise of a field integral sustained in local equilibrium. MI2 asks for the effective stochastic process of these events. The two problems concern the same device. Deriving a distribution from the H6 counter and a record from the H19 receiver would leave the link between them unproved.

### 7.1 · The linearity requirement

In the stationary operating regime let $`\rho_S`$ be a positive trace-class source operator. In the ideal detector response principle (DRP) the nonnegative mean rates $`p_i`$ are additive and positively homogeneous on the admitted cone, each element responds to some source, and $`\sum_i p_i(\rho_S)=\operatorname{tr}\rho_S`$. Dead time and dark counts are absent in the idealization. A fixed nonzero efficiency can instead be included in the intensity calibration.

On the full cone the detector response theorem [[4, Theorem 1]](#paper-bib-ns) gives unique effects

```math
p_i(\rho_S)=\operatorname{tr}(\rho_S E_i),\quad E_i\ge0,\quad\sum_i E_i=I.
```

Indeed, if $`A-B=C-D`$ for positive operators, additivity on $`A+D=C+B`$ makes the extension by differences well defined. On self-adjoint trace-class operators, Jordan decomposition and the rate bound give $`\vert p_i(X)\vert \le\Vert X\Vert _1`$. Complex linear extension and trace duality give a bounded operator. Testing rank-one positives gives positivity, normalization and uniqueness. For countably many elements the sum is understood weakly.

The theorem represents rates once the hypotheses hold. Neither a single source ray nor all diagonal states determine this law. For example $`I/2,I/2`$ and $`(I+\sigma_x)/2,(I-\sigma_x)/2`$ agree on every diagonal input. Recalibrating H6 to $`P_i=T`$ for each intensity holds its mean at $`1/2`$ per block by [(3.1)](#paper-eq-pot). This changes the apparatus.

### 7.2 · A rate test with no recalibration

Consider the H11 receiver with fixed $`g=3/2`$, fixed block duration and a full release as the event. Choose the initial angle uniformly once and iterate $`R`$. The incident process is stationary in block number. For the two signal modes alone take as a *test identification*

```math
\rho_T=\tfrac{1}{2}\mathbb{E}(q_k q_k^{\mathsf{T}})=(T/2)I_2 .
```

The marker is an apparatus reference. Treating $`\rho_T`$ as the source operator is additional to the dynamics.

<a name="paper-prop-rates"></a>

#### Proposition 7.1 · Failure of homogeneous completion rates

For the receiver just specified, at $`T=1/4`$ no fresh cell completes. At $`T=1`$ the lower density of fresh completions is strictly positive in each arm. These statements hold for every initial angle and any fixed finite initial collection of old ready and aged records, with empty input registers and fresh supply as needed.

**Proof.** Write $`b=W-M`$, initially $`-M_0\le0`$. For a deposit $`d`$ the new residual is

```math
b^+=u+(1-[gu]_0^1)^2,\quad u=b+d-1,\qquad [x]_0^1=\min(1,\max(0,x)).
```

Until $`u>0`$ the residual just accumulates the dose. Once $`u>0`$ it enters $`[0,1]`$ and stays there for $`d\le1`$ and $`g\ge1`$. Indeed $`u\le d`$ and, for $`0\le gu\le1`$, $`(1-gu)^2\le 1-u`$. At $`T=1/4`$ every deposit satisfies $`d\le256T/337`$. Hence $`gu<1/2`$ and even the fresh lamp stays below $`3/4`$.

At $`T=1`$, [(3.1)](#paper-eq-pot) ensures a first positive excess after a finite transient. For $`0<u<2/3`$, the function $`u+(1-3u/2)^2`$ has minimum $`5/9`$ at $`4/9`$. Saturation leaves at least $`2/3`$. Thus $`b`$ subsequently remains in $`[1/2,1]`$.

We exhibit an interval of orientations that forces saturation regardless of the incoming residual in that interval of balances. Use $`p=-2\theta_k`$ in A and $`p=\pi-2\theta_k`$ in B. For $`t=\tan(p/2)\in[-0.0901,-0.0899]`$ one has

```math
w_i(k-j)=\tfrac{1}{2}\big(1+\cos(p-2j\varphi)\big),\qquad 0\le j\le6.
```

Starting anywhere in $`[1/2,1]`$ before block $`k-6`$, propagating the six blocks and then the early deposit at $`k`$ gives the outward bounds

```math
b_{\mathrm{early}}\ge0.9283437344,\qquad w_i(k)\ge0.9919473614 .
```

For reproducibility the interval calculation is specified in Appendix [H](#paper-app-extensions). It gives $`g(b_{\mathrm{early}}+256w_i(k)/337-1)>1.02`$. The late cell completes. The angle advances irrationally, so the frequency is at least $`(\arctan(-0.0899)-\arctan(-0.0901))/\pi>0`$. □

**Check** [Seven-block enclosure in rational arithmetic](https://github.com/antaris82/CNNA-Research/blob/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype/check_numbers.py#L197-L237)

A limiting full-release rate, if it exists, cannot be homogeneous on this ray. There is also a stationary reduced version of the argument. At block boundaries the angle and the two residuals alone evolve continuously on $`S^1\times[0,1]^2`$. Average the first $`n`$ iterated laws from uniform angle and zero residuals. Compactness gives a weak limit along a subsequence. Shifting the average changes its value on any continuous test by at most twice the supremum norm divided by $`n`$, hence the limit is invariant. Its angle marginal is uniform. At $`T=1`$ the dose bound in [(3.1)](#paper-eq-pot) forces both residuals into $`[1/2,1]`$ in a uniformly bounded number of blocks. The closed interval therefore has full invariant mass. Apply the finite implication in the proof directly to this law. No passage to a limit of discontinuous indicators is required. This argument gives no stationary law for the growing cell array itself.

The distinction from the metastable-element calculation in [[5, Sec. 7.2]](#paper-bib-n) is concrete. For $`L`$ independent elementary trials each with probability $`\gamma E/L`$, the mean number is $`\gamma E`$ and the probability of none tends to $`e^{-\gamma E}`$. Weak pulses can thus produce rare events. H11 with the specified criterion has an entire interval of positive intensities with zero event rate despite nonzero stored mass. A discriminator on a measured current and a forbidden range of input intensities express different assumptions.

### 7.3 · What must be reduced to obtain a coincidence?

Let $`Q_A,Q_B`$ be commuting output effects, $`V`$ an isometry and $`E_i=V^*Q_iV`$. Inserting $`I=VV^*+(I-VV^*)`$ gives

```math
V^*Q_AQ_BV-E_AE_B=V^*Q_A(I-VV^*)Q_BV.
```

For $`V\psi=(\psi,\psi)/\sqrt{2}`$ and the two summand projections, the compressed joint effect vanishes, but the product of the compressed effects is $`I/4`$. Both marginals commute. The product rule on a common output space [[5, Sec. 9.1]](#paper-bib-n) thus requires care after compression. It is the joint effect whose expectation is being sought.

If a heralded measurement is specified by operations $`\mathcal{I}_{hab}`$ summing to a trace-preserving map, the conditional double response is

```math
p_{11}=\frac{\operatorname{tr}\mathcal{I}_{111}(\rho)}
 {\sum_{a,b}\operatorname{tr}\mathcal{I}_{1ab}(\rho)}
```

when the denominator is positive. Multi-time questions require the successive operations, or an equivalent process retaining the relevant memory. Ignorance of initial detector data does not fix a joint law. Appendix [A](#paper-app-arithmetic) gives two preparations with identical local credit distributions and different coincidence rates.

<a name="paper-sec-conclusion"></a>

## 8 · Conclusion

A pair of local counters can advance by one mark between them after startup. Complementarity and maximal subtraction account for the integer identity. The specified rotation prevents later ties and determines the order. The finite installation realizes that order in completed cells. It needs a matched source, charged supplies, saturation of the pilot and a receiver that can keep up.

The coherent receiver answers a different question. An incoming pair can create its own record correlations and reduce interference. Reversibility and the overlap bound specify what the same receiver can recover or amplify. An independently charged mode can be discharged by the separate state-dependent contact. The derivation of that contact from a common microscopic evolution with a physical work budget remains open.

### Which quantity is being amplified?

| Account | Result | What is still needed |
| --- | --- | --- |
| Wire and inlets | The protected shift retains the squared amplitudes. $`P`$ sets the numerical dose unit. | A physical calibration of flux. A debit cannot be charged to an unchanged record. |
| H11–H17 cells | A ready supply is present in silence. The sum of projected readings can rise while the total cell norm stays fixed. | A material variable, the energy of its levels, its preparation and its reset. |
| H19 markers | The sum $`M L_t`$ grows with redundancy. Every joint positive marker test gives $`L_t`$. | An independently funded device and a criterion for a single localized outcome. |
| Carrier reserve | A selected nonlinear rotation transfers a positive norm from an independent charge and the outgoing shift preserves it. | A microscopic interaction deriving that rotation and a Hamiltonian identifying the transfer with useful work. |

### Two questions for the same detector

For MI1, the preparation with a loaded donor retains an age-indexed record in a fixed region through the second funded contact. Every fixed finite age window still loses the record. One must couple the H17 arrivals, a sustained local response, its debit and its recovery on the same prepared device. In a separate test, two successive late B rows have unequal squares. With a fixed row multiplier, fixed pilot, empty bank and fresh positive reserve, one contact cannot fully deplete both charges (partial study [CL-327](#paper-app-clmap)). A stateful or repeated interaction falls outside that test.

**Lean · CL-327** [Unequal rows](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/df8d8a43c5a64691b76c95d468c348e2/src/WriterTerminal.lean#L40-L54) · [Fixed wiring](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/df8d8a43c5a64691b76c95d468c348e2/src/H17Wiring.lean#L73-L82) · [Installation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/df8d8a43c5a64691b76c95d468c348e2/src/BridgeNoGo.lean#L42-L55)

For MI2, even a distribution of initial credits that gives the correct single-arm rates may give the wrong joint law. A reduction must keep the correlations needed for successive heralds, the registration windows and the response to changing intensity. Proposition [7.1](#paper-prop-rates) excludes one proposed readout under an explicit identification of source and time. It does not exclude other readouts or establish a failure of the response theorem.

#### Experimental consequence

For the fixed splitter the decisive data are the original update indices and same-arm responses on adjacent updates. The published totals cannot supply that test. Neither an assignment of mean weights nor a redundant record selects an individual detector click.

### APPENDICES · PROOFS AND CONTROL EXPERIMENTS

<a name="paper-app-arithmetic"></a>

## Appendix A · Prices, perturbations and lag frequencies

### A.1 · Eventual exclusivity determines both prices

#### One-sided return lemma

Fix a real number $`a`$ and extend $`d_j`$ in [(3.1)](#paper-eq-pot) to integer indices. For each $`\delta>0`$ there are arbitrarily large positive $`p`$ and integers $`m`$ with

```math
0\le h=pa/2-m<\delta,\qquad
 |d_{j+p}-d_j|<\delta\quad\text{for all }j\in\mathbb{Z} .
```

To see this, partition the two-torus into equal squares and subtract two multiples of $`(a/2,\varphi/\pi)`$ in the same square, later minus earlier. Refining gives positive returns arbitrarily close to zero. Their indices are unbounded since the second coordinate is irrational. If the first signed displacement of a sufficiently close return is nonnegative, use that return. Otherwise subtract its index from a much larger return with both errors smaller than half the magnitude of the first displacement. The new first displacement is positive and the second remains small. Uniform continuity of cosine makes the bound independent of $`j`$.

<a name="paper-th-rigid"></a>

#### Theorem A.1

For the orbit [(3.3)](#paper-eq-ideal) with empty counters and arbitrary fixed positive prices, $`D_A(k)+D_B(k)=1`$ for every sufficiently late $`k`$ if and only if $`P_A=P_B=T`$.

**Proof.** Sufficiency is Theorem [3.1](#paper-th-counts). Conversely $`N_A(n)+N_B(n)=n+C`$ on a tail for some integer $`C`$. Set $`a=T/P_A`$, $`b=T/P_B`$. Dividing by $`n`$ gives $`a+b=2`$ by [(3.1)](#paper-eq-pot). Write $`\rho_n=na/2`$ and $`L_t(n)=\rho_n+t d_n`$, extending the cosine formula to all integer indices. Then

```math
N_A(n)=\lfloor L_a(n)\rfloor,\qquad N_B(n)=\lfloor n-L_b(n)\rfloor.
```

Apply the one-sided return lemma with the above $`a`$. At $`n=p+1`$, both $`L_a,L_b`$ are in $`(m,m+1)`$ for small enough $`\delta`$, since $`d_1=0`$ and $`0<a/2<1`$. This forces $`C=-1`$. Thus on the entire tail $`L_a,L_b`$ belong to the same closed unit interval $`[N_A(n),N_A(n)+1]`$.

Assume $`a\ne1`$, and put $`t=\min(a,b)<1`$. For a tail index $`n`$ and integer $`M`$ with $`u=\rho_n-M>0`$ we claim $`u+d_n\ge0`$. If it were negative, the mean of $`L_a,L_b`$ would be below $`M`$. The common interval forces both to be at most $`M`$. Therefore $`u+t d_n\le0`$, so $`u+d_n\le-(1-t)u`$. Take a return with $`2\delta<(1-t)u`$. Replacing $`(n,M)`$ by $`(n+p,M+m)`$ increases $`u`$ by $`h\ge0`$ and $`u+d_n`$ by at most $`2\delta`$. Negativity persists and the same bound renews. This would give $`d_{n+jp}<0`$ for every $`j\ge0`$, contrary to density of the rotation by $`2p\varphi`$.

Now let $`l=\lfloor a\rfloor`$. At a new late return use $`n=p+2,M=m+l`$ and $`n=p-2,M=m-l-1`$. The displacements $`h+a-l`$ and $`h+l+1-a`$ are positive since $`0<a<2`$ and $`a\ne1`$. Their sum is $`1+2h`$. The claim and $`d_{-2}=d_3`$ yield

```math
0\le1+2h+d_{p+2}+d_{p-2}
 \le 1+d_2+d_3+4\delta=1-27\sqrt{7}/64+4\delta .
```

The right side is negative for a sufficiently close return. Hence $`a=b=1`$. □

**Lean** [Reciprocal prices](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Rigidity.lean#L28-L49) · [Price rigidity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/Rigidity.lean#L51-L54)

### A.2 · A scaling test and a restart

An independent way to force maximal subtraction uses a family of runs. At a contact with dose $`C`$ and price $`p`$ suppose $`C/p`$ is nonintegral. Multiply the amplitudes by $`2^j`$ and let $`M_j`$ be the resulting nonnegative integer count. If $`0\le4^j C-pM_j\le L`$ for one finite $`L`$ and $`M_{j+1}+1\le4(M_j+1)`$ for every $`j`$, then

```math
M_0\le C/p=\lim_j 4^{-j}(M_j+1)\le M_0+1 .
```

Nonintegrality forces $`M_0=\lfloor C/p\rfloor`$. The floors themselves satisfy both inequalities by Euclidean division. The scaling relation is additional experimental input.

Even all future port and parity readings do not recover a lost credit. Start a fresh run at $`R^4q_*`$ and reset the marker to one. Its port and marker agree forever with the original run beginning at block four. Figure 2 gives $`D_A(4)=1`$ in the original run, whereas $`w_A(4)<1`$ leaves the fresh A counter empty. The reset changes only the receiver history relevant to this decision.

**Lean** [Repetition test](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/ContactMerge.lean#L138-L145) · [Same future](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/RestartTest.lean#L56-L71) · [Lost credit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/RestartTest.lean#L80-L91)

### A.3 · Perturbations and common initial data

Use unit prices. Write $`W_A(n)+W_B(n)=n+\delta_n`$, $`f_n=\{W_A(n)\}`$, with braces denoting the fractional part. For empty registers the sum of endpoint counts is $`n+\lfloor \delta_n-f_n\rfloor`$. The change of the final floor from one endpoint to the next measures the error relative to one mark. A small total drift need not mean few errors.

Indeed let $`0<\epsilon<1/N`$ and use constant weights $`(1+\epsilon)/2,(1-\epsilon)/2`$. At every $`1\le n\le N`$ the sum of floors is $`n-1`$, by checking even and odd $`n`$. Add $`\epsilon`$ to B at each block. The weights now coincide and the outcomes alternate double and empty after startup. One can make $`N\epsilon`$ arbitrarily small. For the specific rotation and a uniform addition $`0.001/6000`$ to B, exact evaluation gives four empty and four double blocks among $`1,\ldots,5999`$. These counts depend on the orbit's distances to the thresholds.

For a separate test, give H6 initial credits

```math
a_j=(j+1/4)/m,\qquad b_j=1-a_j,\qquad 0\le j<m .
```

Draw $`j`$ uniformly once per run. Compare matched pairs $`(a_j,b_j)`$ with independently selected $`(a_j,b_l)`$. Both arms have identical marginal laws across the two tests. With matching, the cumulative sum including credits is integral at each boundary and neither arm ties. This follows from [(3.3)](#paper-eq-ideal), including the first two boundaries, since the quarter offset excludes an integer or half-integer credit. Thus there is exactly one mark even at block zero.

For independence use $`\sum_{j=0}^{m-1}\lfloor x+(j+d)/m\rfloor=\lfloor mx+d\rfloor`$, proved by counting the residues modulo $`m`$ above the next integer crossing. Take $`d=1/4`$ and, after reversing order in B, $`d=3/4`$. The per-block mean marks differ from $`w_i(k)`$ by less than $`1/m`$. Independent selection factors the joint mean at fixed $`k`$. Now

```math
w_A(k)w_B(k)=\frac{1+\cos(4k\varphi)}8.
```

Averaging over the draw and then over blocks, as both grid size and run length grow, gives marginals $`1/2,1/2`$ in either test but joint means zero and $`1/8`$, respectively. Thus local uncertainty alone does not determine the coincidence law.

**Lean · archive** [Grid count](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/ensemble/GridHermite.lean#L96-L133) · [Paired credits](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/ensemble/GridCoupled.lean#L91-L106) · [Independent draws](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/ensemble/GridComparison.lean#L74-L91)

### A.4 · Coding the rotating sequence by arcs

For every nonzero integer $`j`$ and irrational $`\theta/(2\pi)`$ the mean of $`e^{ij(x+k\theta)}`$ tends to zero by the finite geometric sum. Approximation by trigonometric polynomials gives uniform angular averaging for continuous tests. Bounding an arc indicator by continuous functions that differ only near its endpoints proves the arc rule. We use it on each parity separately, where the rotation step is $`4\varphi`$.

<a name="paper-prop-lags"></a>

#### Proposition A.2 · Lag one and lag two

With $`\beta=\arccos((2\sqrt{7}-3)/4)`$, the normalized-dose benchmark satisfies

```math
C_0=0,\qquad C_1=\frac{\pi-\varphi-\beta}{2\pi}\simeq0.232059,\qquad
 C_2=\frac{7\varphi+\beta-\pi}{2\pi}\simeq0.458101.
```

**Proof.** Let $`x=(2k-1)\varphi`$ modulo $`2\pi`$. Let $`H_j`$ and $`L_j`$ be the arcs of radii $`\varphi,\beta`$ about $`-2j\varphi`$ and $`\pi-2j\varphi`$. They correspond to $`d_{k+j}>0`$ and $`d_{k+j}<-1/2`$. Away from endpoints $`N_A(k)`$ is $`k/2-1+\mathbf{1}_{H_0}`$ for even $`k`$, and $`(k-1)/2-\mathbf{1}_{L_0}`$ for odd $`k`$. Taking differences and using exclusivity gives the following sets of starting angles.

```math
\begin{array}{c|c|c|c}
 k & B(k)& B(k)A(k+1)&B(k)A(k+2)\\ \hline
 \mathrm{even}&H_0\cup L_1& L_1 &(H_0\cup L_1)\setminus(H_2\cup L_3)\\
 \mathrm{odd}&(L_0\cup H_1)^c &(L_0\cup H_1\cup L_2)^c&
 (L_2\cup H_3)\setminus(L_0\cup H_1)
\end{array}
```

Here $`B(k)`$ abbreviates $`D_B(k)=1`$, and juxtaposition denotes intersection. One has $`\pi/5<\varphi<\pi/4`$ and $`\varphi<\beta<\pi-3\varphi`$ since $`\cos(\pi-3\varphi)=9/16<\cos\beta<3/4`$. Adjacent unlike arcs and like arcs two indices apart are disjoint. In each difference the only overlap has centre distance $`6\varphi-\pi`$, between $`\beta-\varphi`$ and $`\beta+\varphi`$. Its length is therefore $`\varphi+\beta-(6\varphi-\pi)`$. For lag one the two lengths are $`2\beta`$ and $`2\pi-4\beta-2\varphi`$. For lag two each is $`7\varphi+\beta-\pi`$. Divide their sums by $`4\pi`$. Lag zero follows from Theorem [3.1](#paper-th-counts). □

**Lean** [Rotation](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagPhase.lean#L105-L119) · [Lag coding](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagCoding.lean#L115-L131) · [Three limits](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagLimits.lean#L68-L72)

For a finite check write $`e^{2ik\varphi}=u_k+i\sqrt{7} v_k`$. Starting from $`(1,0)`$ apply

```math
(u,v)\longmapsto ((u-21v)/8,(3u+v)/8).
```

The deposits and partial sums lie in $`\mathbb{Q}(\sqrt{7})`$. Comparing opposite-sign summands by squaring gives exact floors. The first $`2\,047`$ active starting indices, with the required later blocks included, give pair counts $`0,474,939`$ for lags $`0,1,2`$.

**Lean** [Finite realization](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagLimits.lean#L91-L124) · [Transported records](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagFrame.lean#L86-L94)

### A.5 · Small positive returns

Write $`p=\varphi/\pi`$, $`b=\beta/\pi`$, $`\delta_\ell=\{\ell p\}`$. In turns the two arcs on either parity have lengths $`p,b`$ and their shorter centre separation is $`1/2-p`$. The two gaps have lengths $`\gamma=(1-3p-b)/2`$ and $`\Gamma=(1+p-b)/2`$. An even lag preserves parity. A B-to-A pair is an exit from the B set under translation by $`\delta_\ell`$. Complementing the set exchanges exits and entries, which have equal measure. For $`0<\delta_\ell<\min(p,b,\Gamma)`$ each exit fills at most one adjacent gap and the length supplied by each arc is at most $`\delta_\ell`$. Thus

```math
C_\ell=\delta_\ell+\min(\delta_\ell,\gamma).
```

The displacements $`100p-23`$ and $`752p-173`$ are respectively above and below $`\gamma`$, both in this range. They yield $`G_{BA}(100)\simeq0.029406`$ and $`G_{BA}(752)\simeq0.001592`$. In the 5,999 active blocks the corresponding raw pair counts are $`42`$ of $`5\,899`$ and $`3`$ of $`5\,247`$ possible starts. These nonzero-lag quantities are unrelated to the zero-lag ratio formed from Table 1.

**Lean · archive** [Lag 100](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/lag11/Long11Result.lean#L27-L28) · [Lag 752](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/lag11/Long11Result.lean#L30-L31) · [Common run](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/lag11/Long11Together.lean#L69-L82)

<a name="paper-app-stations"></a>

## Appendix B · Fixed stations, a propagation clock and a laboratory chart

Three experiments with modes separate the age of a stored entry, the travel time of an excitation and the spacing of two stations. The first can be read from a shift, the second requires a launch, and the third requires a spatial assignment.

### B.1 · A finite writer and a transport realization

For $`N`$ packets let the signed H4 rows, in arm order after the two sign changes on B, be

```math
(v_{4k+1},v_{4k+2},v_{4k+3},v_{4k+4})
 =(0,0,c^3q_k,-c q_k),\qquad 0\le k<N .
```

Extend by zero on both sides. A passive writer can realize these data from one initial vector. Indeed, put each row in two equal orthogonal copies, place the rows in order on the incoming half of a bilateral shift and leave the outgoing half empty. One shift removes the first row and prepends it to the outgoing history. Fixed orthogonal changes of basis on the inlet can be undone in the initial preparation. After $`t`$ steps the mode of age $`n`$ carries $`v_{t-n,i}`$ in each copy on arm $`i`$. Thus the stored squared norm is $`2\sum_{j=1}^t v_{j,i}^2`$. Writing $`\omega=c^6+c^2`$ and $`P=4\omega`$, the total input cost is $`2\omega N\Vert q_0\Vert ^2`$ and the arm increment per packet is $`P w_i(k)`$. This existence proof loads the angles in advance. It works for each finite $`N`$ separately.

<a name="paper-def-h7"></a>

#### Transport (H7)

On $`\ell^2(\mathbb{Z};\mathbb{R}^2)`$ put a right and a left amplitude $`(r_j,l_j)`$ at every site. With $`M_\alpha`$ the plane rotation by $`\alpha`$, two layers act by

```math
(u_j,v_j^{\mathrm{loc}})=M_\alpha(r_j,l_j),\qquad
 (r'_j,l'_{j-1})=M_\beta(u_{j-1},v_j^{\mathrm{loc}}).
```

Each layer partitions the coordinates into disjoint pairs, so reversing their order and transposing both rotations gives the inverse. For a point input $`q`$ at $`j`$, the sites $`j\pm d`$ stay dark before step $`d\ge1`$. At step $`d`$ the two outward amplitudes in right, left order are

```math
\cos\beta\,(\cos\beta\cos\alpha)^{d-1} M_\alpha q .
```

Only the outer predecessor can reach either front. The first step transmits the rotated input with factor $`\cos\beta`$, and each further outward step introduces both cosines. This proves the formula by induction. The support bound alone gives no arrival guarantee. For $`\alpha=\pi/2`$, $`\beta=0`$ the square of the step is minus the identity.

**Lean** [Front amplitudes](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/FrontArrival.lean#L133-L155) · [First arrival](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/FrontDistance.lean#L51-L74) · [Trapped input](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/FrontDistance.lean#L107-L119)

With $`\alpha=\beta=0`$ the step $`T_0`$ is ballistic. A two-sided pulse reaches site $`i`$ at $`\vert i-j\vert `$. Two launches at $`0,-d`$ give times $`u=\vert i\vert `$, $`v=\vert i+d\vert `$ and hence $`2di=v^2-u^2-d^2`$. This identifies a site relative to two fixed anchors. A common translation is invisible.

To replay the writer, load the right amplitude $`v_{j,B}`$ at site $`-j`$ and the left amplitude $`v_{j,A}`$ at $`+j`$, $`1\le j\le4N`$. At the outward tap on arm $`i`$ at distance $`a_i`$, use a signed exchange with an empty inlet followed by a protected shift. Following the characteristic backwards from the tap never encounters an earlier exchange of that direction. At tick $`j+a_i+n`$ the stored amplitude of age $`n`$ is therefore $`v_{j,i}`$. With a single copy the launch costs half the writer's norm squared. The factor two in the dose restores the writer convention.

**Lean** [Ranging](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/BallisticRanging.lean#L55-L62) · [Storage delay](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/TrainReader.lean#L98-L113) · [Station counts](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/TrainLag.lean#L107-L117)

### B.2 · Which interval is measured?

#### A quadratic representation

Use metric $`\langle\ ,\ \rangle_L`$ of signature $`(+---)`$ and normalize the total intensity to one. For $`\zeta=c+\mathrm{i} s`$ and $`z_k=(x_k+\mathrm{i} y_k)/\Vert q_0\Vert `$, set

```math
V_k=(1,\Re z_k^2,\Im z_k^2,0),\qquad
 X_{k,n}=\sum_{j=0}^{n-1}V_{k+j},\qquad s_n=\Im(\zeta^n).
```

Every $`V_k`$ is null. Since $`z_{k+1}^2=\zeta^2 z_k^2`$, taking a real part and summing a geometric series give

```math
Q_L(V_{k+n}-V_k)=-4s_n^2,\qquad
 Q_L(X_{k,n})=n^2-s_n^2/s^2 ,
 \qquad Q_L(Y):=\langle Y,Y\rangle_L .
```

Nonreturn makes distinct readings spacelike as points. As increments two or more have timelike sum since $`2s>1`$. Pairing $`V_k`$ with $`(1,\mp1,0,0)`$ and dividing by two recovers $`w_{A,B}(k)/T`$, $`T=\Vert q_0\Vert ^2/2`$. Joint Lorentz transformation of data and analyzers preserves the cumulative readings and thus their counts at fixed labels. This calculation supplies no positions for the detectors.

**Lean** [Null reading](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/ScreenTransport.lean#L109-L113) · [Pairing](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/ScreenLag.lean#L73-L77) · [Segment](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/ScreenSeries.lean#L140-L152)

<a name="paper-par-fold"></a>

#### Unfolded delays and folded positions (H8)

Put $`M=b+d`$ with $`b,d>0`$ integral. Keep the probes at $`-M,M`$ and change the optical splitter address from $`0`$ to $`-d`$. Path lengths $`(M,M)`$ become $`(b,M+d)`$, so the differential delay increases by $`2d`$. In units of one tick with limiting speed one, assign site $`i`$ the worldline $`(t,f(i),0,0)`$ with $`f`$ nondecreasing, $`1`$-Lipschitz and $`f(-d)=f(0)`$. For the baseline $`D=f(M)-f(-M)>0`$ this gives $`D\le2M-d=2b+d`$. The bound is attained by

```math
f(i)=i-\max\{-d,\min\{i,0\}\},
```

whose increments vanish across the fold and equal one elsewhere. For simultaneous launches the two squared intervals are $`-D^2`$ and $`4d^2-D^2`$. The moved pair is timelike for every allowed chart exactly when $`2b<d`$. The extremal chart proves necessity, including the null boundary. For an additional relative time offset bounded by $`\epsilon`$, the two strict signs persist if $`\epsilon<D`$ and $`D+\epsilon<2d`$. These are statements about opportunities for contact.

**Lean** [Three charts](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/Ambiguity.lean#L58-L94)

**Lean · archive** [Uniform sign](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/space/UniformSign.lean#L37-L69)

<a name="paper-par-si"></a>

#### Illustrative calibration (H9)

In the geometry of [[3, Figs. 2–3]](#paper-bib-g), moving a fibre delay of about $`50\,\mathrm{ns}`$ changes the path difference by about $`100\,\mathrm{ns}`$. For illustration assign $`1\,\mathrm{ns}`$ per tick, $`b=7`$, $`d=50`$ and $`33\le D\le34`$ light-ticks for a separation near $`10\,\mathrm{m}`$. The first nonzero row of $`q_*`$ reaches the taps at $`(60,60)`$ or $`(10,110)`$. Taking one tick as the *entire* offset budget gives squared intervals at most $`1-33^2=-1088`$ and at least $`99^2-34^2=8645`$, respectively. The bracket is illustrative. The one-tick budget covers the two contacts of an unpadded block and need not cover a delayed completion. At equal raw times the second geometry aligns B with A twenty-five unpadded blocks later. Delay correction instead compares the same source block. Neither the laboratory gate width nor the shift index calibrates a tick.

<a name="paper-app-receiver"></a>

## Appendix C · Active cells at finite gain

The distinction between accumulated weight and the number of completed cells already appears for a prescribed train. Throughout these two appendices the receiver sees the benchmark $`q_*=(1,-1)^{\mathsf{T}}`$ with its own flight delay removed. Write $`W`$ for its current cumulative dose, $`W_i(n)`$ for that dose after $`n`$ blocks in arm $`i`$, and $`w_i(k)`$ for the increment in block $`k`$. Each block supplies four successive increments $`0,0,\eta w_i(k),(1-\eta)w_i(k)`$, with $`\eta=81/337`$. The factor $`P=3033/1024`$ converts $`W`$ to the writer's units. The gain used below is $`g=KP`$, where $`K`$ acts in those units.

### C.1 · The cell map and its control

Use mutually orthogonal ready, armed and record vectors $`r,h,d_1,d_2,\ldots`$ of squared norm two. The release isometry $`U`$ fixes $`r`$, sends $`h`$ to $`d_1`$ and shifts $`d_j`$ to $`d_{j+1}`$. A projection $`Q`$ kills $`r,h`$ and the $`Qd_j`$ are orthonormal. For a state $`v`$ write $`\ell(v)=\Vert Qv\Vert ^2`$. Here is an explicit realization on the unused modes. Put $`d_0=h`$, adjoin orthogonal $`d_j`$ for $`j<0`$ and $`e_j`$ for $`j\ge1`$, each of squared norm two. Shift $`d_j\mapsto d_{j+1}`$ bilaterally and fix $`r`$ and every $`e_j`$. Project orthogonally onto the closed span of $`d_j+e_j`$ for $`j\ge1`$. Then $`Qd_j=(d_j+e_j)/2`$ for positive $`j`$, as required. This realizes the same live readout and makes $`U`$ onto. The one-sided restriction alone would only be isometric.

The controlled contact H10 uses a scalar $`z\in[0,1]`$ and acts by

```math
n_z=\sqrt z\,r-\sqrt{2-z}\,h,\qquad
 F_z v=U\bigl(v-\tfrac{1}{2}\langle n_z,v\rangle n_z\bigr).
```

Since $`\Vert n_z\Vert ^2=4`$, the expression in parentheses is a reflection. In particular $`F_zr=(1-z)r+\sqrt{z(2-z)}\,d_1`$, with record weight $`f(z)=1-(1-z)^2`$. A fixed $`F_z`$ preserves all pairings. A rule choosing $`z`$ from an unchanged signal generally fails to do so on the direct sum. For example, the same $`r`$ in two runs contributes two to the initial pairing, but $`F_0r`$ and $`F_1r`$ contribute zero.

In H11 one charged cell is supplied per arm per tick, including silent ticks. Old cells shift by $`U`$. Let $`M`$ be the sum of the old record weights, $`b=W-M`$, and $`d`$ the next dose increment. Put $`[x]_0^1=\min(1,\max(0,x))`$. The fresh cell reads $`W+d`$ and the old $`M`$ locally. Its update gives

<a name="paper-eq-receivermass"></a>

```math
u=b+d-1,\qquad z=[gu]_0^1,\qquad
 M^+=M+f(z),\qquad b^+=u+(1-z)^2 .
\tag{C.1}
```

The formula for $`M^+`$ uses orthogonality after projection and preservation of older record ages under the shift. All cells keep their squared norm two. Including unused cells, $`L`$ pairs therefore contribute $`4L`$ to the conserved squared norm. The input controls where that weight resides. No amount $`P`$ is debited from the signal when a cell completes.

**Lean** [Fixed control](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/WindowRelease.lean#L59-L62) · [Lamp formula](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/RegrowthCell.lean#L113-L135) · [Stock budget](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/FiniteBench.lean#L87-L92)

<a name="paper-prop-receiverfinite"></a>

#### Proposition C.1 · Finite realization

For every finite number of blocks a common gain suffices to realize all H6 early and late increments as full H11 releases, for either arm and both flight settings, with supply through the last observation.

**Proof.** Suppose $`M`$ equals the previous reference count $`j`$. Write the new dose as $`j'+\rho`$, with $`j'-j\in\{0,1\}`$. At a positive benchmark contact $`0<\rho<1`$. If $`j'=j`$ the control vanishes. Otherwise $`u=\rho`$ and $`g\rho\ge1`$ suffices for a full release. Select $`g`$ strictly above the largest reciprocal on this finite list and induct, starting with $`M=0`$. Zero inputs before arrival leave the cells ready. The strict inequalities also give stability under sufficiently close finite preparations with the same writer unit. The reference integers occur only in this proof. □

**Lean** [Gain and cutoff](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/UniformGain.lean#L69-L84)

**Lean · archive** [Finite prototype](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/trigger/BenchProtocol.lean#L46-L58)

#### A separate one-cell test

To isolate the role of the onset, let a source state initially $`(1,0)`$ rotate through $`2\pi/3`$ and shrink by $`\sqrt e`$ per tick, with $`e=1/64`$. Before shrinking, emit $`\sqrt{1-e}`$ times the state. Accumulate half the squared sum and half the squared difference of the emitted coordinates in $`B_+,B_-`$. Their total after $`t`$ emissions is $`1-e^t`$. Each arm now reuses a single cell, controlled by $`[512(B_\pm-1/2)]_0^1`$ from the *previous* sums. Both first sums equal $`63/128`$. The second minus sum gains $`(1-e)e(1+\sqrt{3}/2)/2`$, reaching at least $`1/2+1/512`$. Monotonicity and the total bound keep the plus sum below $`1/2`$ forever. Only the minus cell releases, at tick three. With zero rotation neither releases. With the original rotation and onset $`1/4`$ both release at tick two. The same norm budget admits all three outcomes.

### C.2 · Tracking and failure of exact completion

Return to H11 with fresh cells. For $`g\ge1`$, $`0\le b\le1`$ follows by induction. For $`u\le0`$ the new balance is $`b+d\le1`$. For $`u>0`$ we have $`u\le d\le1`$ and $`u\le z\le f(z)\le1`$. Thus after $`n`$ blocks,

```math
n-2\le M_A+M_B\le n,\qquad
 |M_i-n/2|\le 1+2/\sqrt{7} .
```

Yet $`u\le d\le256/337`$ rules out any completion for $`1\le g<337/256`$. For $`0<g<1`$ the invariant $`gb\le1`$ suffices. It gives $`gu\le1-g(1-d)<1`$, and in the active case $`gb^+\le z+(1-z)^2\le1`$. Zero gain gives no response. Hence even a mean weight of $`1/2`$ per arm is consistent with zero completed cells.

**Lean** [Bounded residual](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/DotFixedGain.lean#L77-L96)

**Lean · archive** [Mean mass](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/fixed/ArmRate.lean#L150-L158) · [Weak gain](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/fixed/WeakGain.lean#L111-L126)

<a name="paper-prop-receivergap"></a>

#### Proposition C.2 · Recurrent gaps

For each fixed finite $`g\ge1`$ there are $`J_0\ge1`$ and $`\epsilon>0`$ such that every $`J_0`$ consecutive blocks after startup include a block in which all eight fresh weights are below $`1-\epsilon`$.

**Proof.** Set $`a=1/(2g)`$. After block zero each balance is $`1/2`$. Thereafter $`a\le b\le1`$. Inactive steps cannot decrease $`b`$, saturation leaves $`b^+\ge1/g`$, and a partial step satisfies $`gb^+\ge z+(1-z)^2\ge1/2`$.

Let $`\varphi=\arccos(3/4)`$, so the port angle is $`\pi-\varphi`$. The endpoints

```math
W_A(j)=j/2+\bigl(\cos((2j-1)\varphi)-3/4\bigr)/\sqrt{7}
```

have the following uniform return property. There is a $`B`$ such that for every $`n`$ and real $`y`$ some $`n<j\le n+B`$ satisfies $`W_A(j)-y\in\mathbb{Z}+(a/4,3a/4)`$. Indeed on each parity the cosine argument advances by the irrational rotation $`4\varphi`$. A sufficiently long finite initial orbit is a net of any prescribed accuracy by density and compactness. Every translated orbit segment has the same property. The two parity images modulo one are intervals of length $`2/\sqrt{7}>1/2`$ translated by $`1/2`$. Target $`y+a/2`$ on the appropriate image and take the net fine enough for an error less than $`a/4`$.

Suppose every block in a window of length $`B`$ has a weight at least $`1-\epsilon`$, with $`B\epsilon\le a/8`$. Select one such weight in each block. Take $`y=M_A(n)`$ and split at the return $`j`$. If $`x`$ selected weights in the first part belong to A, its mass gain $`D`$ there satisfies $`D\ge x-B\epsilon`$. Write $`W_A(j)-y=m+v`$ with $`m`$ integral and $`a/4<v<3a/4`$. If $`D<x+v`$, the balance at $`j`$ is $`m-x+(v+x-D)`$, with the parenthesis strictly between zero and $`a`$. This contradicts the balance bounds, including the endpoint $`b=1`$. Thus $`D\ge x+v`$. Adding the remaining selected weights yields combined mass gain greater than $`B+a/8`$. Over $`h`$ disjoint consecutive windows this would exceed $`hB+2`$ once $`ha/8>2`$, whereas the total input is $`hB`$ and the initial balance sum is at most two. Take $`J_0=hB`$. □

**Lean · archive** [Window estimate](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/sweep/RobustGap.lean#L31-L46) · [Recurrent gaps](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/sweep/RobustGap.lean#L55-L77)

#### Onset of a first completion

For the benchmark with initially empty tapes, a separate integer interval calculation places the infimum of gains allowing any completion in $`[1.368916732215,1.368916732216)`$. The interval certificate covers startup and then propagates every admissible incoming balance in $`[1/2,1]`$ through 120 preceding blocks. In the gain range requiring this check the lower bound follows from the minimum $`1/g-1/(4g^2)>1/2`$ of $`u+(1-gu)_+^2`$ on $`u\ge0`$, where $`x_+=\max(x,0)`$. A strict saturation witness at the upper endpoint persists for slightly smaller gains by continuity. This numerical test concerns a single success. Proposition [C.2](#paper-prop-receivergap) concerns the recurrent failure of near-completion.

<a name="paper-app-service"></a>

## Appendix D · Self-contact, completion and the cost of waiting

### D.1 · How a completed cell can cause an overcount

Under H12 the fresh cell still uses the pre-update $`M`$ in [(C.1)](#paper-eq-receivermass). Each old cell now undergoes $`F_z`$ with $`z=[\kappa\ell]_0^1`$, $`\kappa\ge0`$, computed from its own weight. For $`v=\alpha r+\sum_j c_jd_j`$ the normalization gives $`\alpha^2=1-\ell`$. The new age-one term and the shifted older terms are orthogonal even after projection. Consequently

<a name="paper-eq-renewalcell"></a>

```math
\ell^+=H(\ell)=1-(1-\ell)(1-\kappa\ell)_+^2 .
\tag{D.1}
```

At $`\kappa=1`$ the unrecorded fraction is cubed. For $`0\le\kappa\le1`$ a partial cell remains partial at every finite time. For $`\kappa>1`$, $`H(\ell)\ge\kappa\ell`$ below saturation, since $`(1-\ell)(1-\kappa\ell)^2\le1-\kappa\ell`$ there. Thus every positive seed completes in finite time. There is no common completion time for all seeds, since $`H(\ell)\le(1+2\kappa)\ell`$.

**Lean** [Subcritical case](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/RegrowthEnd.lean#L111-L132) · [Completion criterion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/H12Latency.lean#L89-L100) · [Late seed](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/RegrowthLatency.lean#L99-L109)

Suppose $`g\ge1`$ and $`\kappa>1`$. Let $`J`$ count cells with positive weight. The inequality $`W-M\le1`$ survives, since self-contact adds nonnegative mass to the fresh-cell update. Indeed, if the old balance is negative, the new excess cannot be positive. Silence therefore starts no cell. After stopping the input and allowing enough updates, the number completed is exactly $`J`$. At a positive benchmark endpoint, $`J\ge M\ge W-1`$ and nonintegrality give $`J\ge\lfloor W\rfloor`$.

#### A four-block counterexample

Take $`g=\kappa=2`$. In A the dose at the end of the first three blocks is $`3/2-15\sqrt{7}/64<1`$. The last block adds $`w=1/2+45\sqrt{7}/256`$. Write $`W_e=W_A(3)+\eta w`$ and $`W_l=W_A(3)+w`$. Substitution gives

```math
1<W_e<W_l<2,\qquad
 \tfrac{1}{4}<m=f(2(W_e-1))<\tfrac{1}{2},\qquad
 \tfrac{1}{2}<2(W_l-1-m)<1 .
```

The late admission sees the early cell with weight $`m`$, so a second cell starts. Neither is full at that admission, but both then exceed $`1/2`$ and both complete at the next silent tick. The reference count is one. The error concerns the number of cells started, so further waiting after the train cannot correct it.

**Lean · archive** [Four-block witness](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/breach/BreachPair.lean#L82-L89)

<a name="paper-prop-receiversurplus"></a>

#### Proposition D.1 · Surplus at stopping times

Let $`g\ge1`$ be finite and $`\kappa\ge2`$. For each arm the set of train lengths at which its settled count exceeds the H6 count has positive lower density. The conclusion persists for a fixed schedule of at most $`L_0`$ additional silent ticks between successive contacts.

**Proof.** Put $`\sigma=1`$ for A and $`-1`$ for B. Choose $`k=2m-(1-\sigma)/2`$, $`t=(2k-1)\varphi`$ and $`(c',s')=\sigma(\cos t,\sin t)`$ with $`s'>0`$. Summing the benchmark doses gives

```math
\begin{aligned}
W_i(k)&=m-\delta, &
 \delta&=(1-\sigma)/4+(3\sigma/4-c')/\sqrt{7},\\
 w_i(k)&=(4-3s'-\sqrt{7}c')/8, &
 w_i(k-1)&=(4-3s'+\sqrt{7}c')/8 .
\end{aligned}
```

On $`[.747,.748]`$ for $`c'`$ in A and $`[.570,.5715]`$ in B, substitution of $`s'=\sqrt{1-(c')^2}`$ gives $`0<\delta<.002`$, $`.002<w_i(k)<.005`$ and $`.35<w_i(k-1)<.55`$. At the two endpoints $`e=\eta w_i(k)-\delta`$ is respectively below $`-.0002`$ and above $`.0001`$. Hence the open condition $`0<e<1/(2000g(1+2\kappa)^{L_0})`$ occurs with positive frequency by equidistribution on this parity.

The reference count is $`m-1`$ after both $`k-1`$ and $`k`$ blocks. If neither length already has a surplus, block $`k-1`$ started no cell. Its late admission therefore saw $`M\ge m-1-\delta`$ among $`m-1`$ positive cells. Each had weight at least $`1-\delta`$ and completed in that update. The next early dose starts one cell, of weight at most $`2ge`$. Even with the extra ticks this contributes less than $`.001`$ at the late decision. Since $`(1-\eta)w_i(k)>.001`$, a second cell starts, while the reference count after $`k+1`$ blocks is only $`m`$. Every such triple contains a surplus and each length belongs to at most three triples. □

### D.2 · Exact service of finite inputs

Under H13 a receiver can hold the current dose while old cells continue to evolve. It admits the next sample immediately if the previous one started no cell. Otherwise, when $`\kappa\ell\ge1`$ for the selected cell, it performs one final held tick before advancing. An alternative is to prepare silent rows at the source, keeping H12 unchanged.

<a name="paper-prop-settledschedule"></a>

#### Proposition D.2 · Settled contact counts

Let $`g\ge1`$, $`\kappa>1`$, and supply one ready cell per receiver tick. H13 completes every finite benchmark train with the H6 count after each serviced contact. Alternatively, one common finite source schedule gives both counts in a single run, at the ends of the respective delay-corrected intervals.

**Proof.** Assume $`j`$ cells are full and all others ready, with $`j\le W<j+1`$. For the next dose set $`v=W+d-j-1<1`$. If $`v\le0`$, no cell starts. Equality at a positive contact is excluded by nonintegrality. If $`v>0`$, the initial weight $`\ell_0=1-(1-gv)_+^2`$ is at least $`v`$. Thus $`W+d\le j+\ell_0+1`$. During the hold the mass cannot decrease, so no fresh cell starts. The selected cell completes in finite time. The new count $`j+1`$ is the floor of $`W+d`$, which proves the induction.

For the source schedule set $`\ell_m=H^m(\ell_0)`$ when $`v>0`$. With no pause, settlement requires and suffices that $`gv\ge1`$. With $`d_*`$ silent ticks, $`d_*>0`$, the corresponding condition is $`\kappa\ell_{d_*-1}\ge1`$ by [(D.1)](#paper-eq-renewalcell). Take the maximum of the two least sufficient waits at each row. Transport preserves the inserted zeros. Prior settled counts determine each new excess, so these waits are minimal among common schedules requiring settlement after every row. □

**Lean · archive** [Settled counts](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/service/ServicePair.lean#L53-L64) · [Common schedule](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/pad8/PadVariableRun.lean#L71-L92) · [Earliest release](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/fast9/FastOptimal.lean#L66-L91)

#### Throughput

At the end of service of $`t`$ samples in $`u`$ ticks with $`j`$ records, H13 requires $`u\ge t+j`$, including the mandatory held tick for an immediate completion. Across both arms $`n`$ blocks give $`n-1`$ records. With one arrival per tick, serial service and no compression, the larger backlog at the respective service endpoints is at least $`\lceil(n-1)/2\rceil`$ if arrivals continue. A finite buffer cannot support this rate indefinitely.

**Lean · archive** [Serial capacity](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/dot8/DotServiceBudget.lean#L96-L104)

For $`6\,000`$ blocks at $`g=\kappa=2`$, interval calculations give the following common source schedules. Each includes the $`24\,000`$ original rows. The $`816`$ immediate completions explain the difference between the last two lengths.

| Source rule | Extra rows | Total rows |
| --- | --- | --- |
| Seven silent rows per contact | $`84\,000`$ | $`108\,000`$ |
| First permission under H13 | $`10\,384`$ | $`34\,384`$ |
| First completion under H12 | $`9\,568`$ | $`33\,568`$ |

For these schedules, with fixed gains and timing, an absolute error of at most $`5\cdot10^{-7}`$ in each *cumulative* reading, including silence, preserves the counts in the interval test. This finite tolerance does not bound the drift per pulse independently. For $`1\le g<337/81`$, the early excess never exceeds $`81/337`$, so early completion needs a further tick. Since the next block already has two silent rows, successive completions on a common settled schedule are separated by at least four corrected ticks. Raw receiver indices need not retain this separation.

### D.3 · Waiting times of the benchmark

<a name="paper-prop-waitinglaw"></a>

#### Proposition D.3 · Frequency and worst case

Fix $`1\le g<\infty`$ and $`\kappa>1`$. For either arm and each contact type the limiting fraction of blocks requiring more than $`m`$ extra H13 ticks exists and is $`\Theta((1+2\kappa)^{-m})`$ as $`m\to\infty`$. Let $`D_{\min}(N)`$ be the least common number of silent H12 ticks after each contact sufficient to settle both arms through $`N`$ blocks. Then $`D_{\min}(N)=\Theta(\log N)`$. The same order holds for the common H13 service allowance, including its final held tick.

**Proof.** *From excess to time.* At a start with settled previous contacts the positive excess $`v`$ is the fractional part of the new cumulative dose. Write $`\lambda=1+2\kappa`$, $`x_0=f(\min(1,gv))`$ and $`x_{j+1}=H(x_j)`$, where $`H(x)=1-(1-x)\max(0,1-\kappa x)^2`$. For $`m\ge1`$ the extra tick required even for immediate completion has been allowed. A start still waiting has $`x_m<1`$. We claim

```math
0<v<\frac{1}{2g\lambda^m}
 \ \Longrightarrow\ x_m<1
 \ \Longrightarrow\ 0<v<\frac{\lambda}{(\kappa-1)\lambda^m}.
```

Indeed $`v\le x_0\le 2gv`$ and $`H(x)\le\lambda x`$. Conversely, if $`x_m<1`$, then at every earlier step $`z=\kappa x_j<1`$ and

```math
H(x_j)=\lambda x_j(1-z)^2+z^2(3-2z),\qquad
 1-H(x_j)=(1-x_j)(1-z)^2.
```

Induction yields $`\lambda^j x_0(1-x_j)\le x_j`$. Since $`\kappa x_{m-1}<1`$,

```math
(\kappa-1)\lambda^{m-1}v
 \le \kappa\lambda^{m-1}x_0(1-x_{m-1})
 \le \kappa x_{m-1}<1 .
```

**Lean** [Iterated bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3Window.lean#L60-L91) · [Excess window](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3Window.lean#L138-L161) · [Held ticks](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3Start.lean#L116-L135)

*From time to frequency.* Put $`\sigma=1`$ for A and $`-1`$ for B. On parity $`p=k\bmod2`$, subtract $`\lfloor k/2\rfloor`$ from $`W_i(k)+f w_i(k)`$, now using $`f=\eta`$ or $`1`$ for the contact fraction. With $`t=(2k-1)\varphi`$ the remainder is

```math
c_f+\sigma\left(\frac{\cos t}{\sqrt{7}}-\frac{f}{2}\sin(t+\varphi)\right),
 \quad c_f=\frac{p+f}2-\frac{3\sigma}{4\sqrt{7}},
 \quad R_f^2=\frac{1}{7}-\frac{f(1-f)}4 ,
```

where $`R_f`$ is the amplitude. Every integer crossing is transverse. Indeed $`(a-c_f)^2`$ is irrational for an integer $`a`$ except when $`a=p=f=1`$, in which case it is $`9/112\ne R_f^2`$. At each early crossing used in Proposition [D.1](#paper-prop-receiversurplus) the incident dose is positive. For a late crossing take $`p=1`$ and $`t=-\varphi`$, where the late increment is $`(1-\eta)/2`$ for either arm.

Partition each parity circle at the integer crossings of the previous and current readings. On each open piece the two floors are constant and determine whether a start occurs. Both the initial response and $`H`$ are nondecreasing. Thus for fixed $`m`$ the waiting condition at a start cuts the current sinusoid at a single excess level. The event is a finite union of arcs up to endpoints, so equidistribution on each parity gives a limiting frequency. For $`m=0`$ use the compulsory tick directly. Near any transverse crossing the arc with fractional part in $`(0,\delta)`$ has length comparable to $`\delta`$. There are finitely many crossings. At the positive-increment crossings above, that entire one-sided arc consists of starts for small enough $`\delta`$. Applying the two bounds on $`v`$ proves the frequency estimate.

**Lean** [Actual starts](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualCode.lean#L221-L229) · [Full mean](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitingMean.lean#L117-L123) · [Quadratic gains](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitRate.lean#L146-L205)

*Lower bound for the common pause.* Put $`J=\lfloor N/2\rfloor`$. Two of $`0,4\varphi,\ldots,4J\varphi`$ lie in one of $`J`$ equal arcs modulo $`2\pi`$. Their difference gives $`1\le j\le J`$ with $`4j\varphi`$ within $`2\pi/J`$ of a full turn. At $`n=2j`$ the two final doses are $`j\pm d_n`$, with

```math
0<|d_n|\le \frac{2\pi}{\sqrt{7} J}
```

by Theorem [3.1](#paper-th-counts) and the Lipschitz bound for cosine. At exact return the smaller late increment in block $`n-1`$ would be $`(1-\eta)(1/2-3\sqrt{7}/16)>0`$. By continuity both late increments exceed $`\vert d_n\vert `$ for large $`J`$. The arm just above $`j`$ has therefore started at the late contact with excess $`\vert d_n\vert `$. Since $`x_m\le 2g\lambda^m \vert d_n\vert `$, the common pause is at least $`\log_\lambda J-O(1)`$. The arm can depend on $`J`$.

*Upper bound.* On either parity the phase advances by $`\xi=e^{4i\varphi}`$, algebraic and of infinite order. Every crossing phase is algebraic on the unit circle by the quadratic equation for $`e^{it}`$. Divide it by the initial phase to get a target $`\zeta`$. By algebraic separation [[12, Cor. 6]](#paper-bib-ow), $`\vert \xi^j-\zeta\vert >j^{-D}`$ for $`j\ge2`$ when the two numbers differ, for some $`D>0`$ depending on the pair. Theorem [3.1](#paper-th-counts) excludes exact ties at the contacts. Take the largest exponent over the finite target list and allow for the first two indices. Transversality near each crossing and compactness away from the crossings bound every positive excess through $`N`$ below by $`cN^{-D}`$ for some $`c>0`$. The time estimate then gives a sufficient pause of $`D\log_\lambda N+O(1)`$. Induction over contacts is legitimate because settlement restores the reference floors each time. We have not evaluated the separation constants. The result gives no optimum for variable schedules. □

**Lean · CL-325** [Finite pause](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3FinitePause.lean#L184-L211) · [Lower bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3QuantitativeReturn.lean#L159-L178) · [Affine upper bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3LinearPause.lean#L138-L144) · [Separation criterion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3LinearPause.lean#L414-L417)

#### Counting the last tick

At a positive start put $`r=\min\{j\ge0:\kappa x_j\ge1\}`$. H13 takes $`r+1`$ extra ticks, including the final held update. For H12 the least wait is zero if $`x_0=1`$, and $`r+1`$ otherwise. With no start both waits vanish. Taking maxima over both arms and both contacts gives the common H13 allowance

```math
D_{13}(N)=
 \begin{cases}
 0 & \text{if no cell starts},\\
 \max\{1,D_{\min}(N)\} & \text{otherwise}.
 \end{cases}
```

Indeed the only changed entries in this maximum are immediate completions. For $`N=2`$ only the late B contact of block $`1`$ starts a cell. Its excess is $`3\sqrt{7}/16`$, so $`g=3`$ gives $`D_{\min}(2)=0`$ and $`D_{13}(2)=1`$.

**Lean · CL-325** [Completion test](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3FinitePause.lean#L50-L55) · [Least pause](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3FinitePause.lean#L213-L218) · [Conditional logarithmic bounds](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3ActualPauseBand.lean#L109-L127)

As a finite check at $`g=\kappa=2`$, the maxima of $`r`$ through $`10^2,10^3,10^4,10^5,10^6`$ blocks were $`3,5,6,7,8`$. The corresponding H13 maxima were $`4,6,7,8,9`$. Calculations at 45 and 70 decimal digits agreed. These finite values do not determine the asymptotic exponent.

#### Two different limits

For the formal frequency comparison use $`m\ge1`$. At $`m=0`$ the code tests for a positive start with $`x_0<1`$. An immediately complete start has code zero there and still owes the final held update under H13. For fixed $`m`$ first average over the full block sequence. Only then let $`m`$ grow. In the native quadratic domain the resulting means $`a_m`$ satisfy

```math
0<A\le(1+2\kappa)^m a_m\le B
```

for all sufficiently large $`m`$, with constants allowed to depend on the arm, contact and gains. The proof uses the actual calibrated starts ([CL-324](#paper-app-clmap)).

**Lean** [Conditional rate](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3RealGainBounds.lean#L172-L248) · [Coding implies LPO](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3CodeBoundary.lean#L191-L202)

A tail law alone cannot bound the worst wait. For example, changing a sequence of waits at indices $`2^j`$ to $`2^j`$ preserves every fixed-threshold limiting frequency and forces at least linear growth of the maxima along a subsequence. This auxiliary sequence makes no claim to follow the calibrated orbit. The separation argument above is needed independently.

<a name="paper-app-source"></a>

## Appendix E · A finite source, two clocks and one coupled run

A sequence of equal inputs can replace the prescribed directions of Appendix [B](#paper-app-stations). There are two separate problems. A source must advance the port phase once per delivered packet. A receiver must have time to finish a record before the next relevant contact. We first solve the phase problem in delivery order, then specify the full state of the model at each intervening update.

### E.1 · Equal supplies and the pilot

<a name="paper-def-h14"></a>

#### Source coupling (H14)

The working vector $`X=(x,u,v)`$ consists of a bank $`x\in\mathbb{R}^2`$ and two square-summable sequences of pairs, incident $`u`$ and outgoing $`v`$. Let $`0<a<1`$, $`a^2+b^2=1`$. The step $`U`$ is

```math
x'=R(ax-bu_0),\quad v'_0=bx+au_0,\quad
 u'_j=R u_{j+1},\quad v'_{j+1}=v_j\quad(j\ge0).
```

The collision of $`x,u_0`$ is orthogonal. Rotating the remaining inputs with the bank and reindexing all pairs gives an invertible isometry. For instance $`(a,b)=(1/8,-3\sqrt{7}/8)`$ is admissible. Synchronization of these rotations is an apparatus choice.

#### Proposition E.1 · Matching the bank

Set $`r=(1+a)/b`$ and load $`N`$ equal inputs $`-q`$ followed by zeros. The output $`y_k`$ written on delivery $`k`$, starting at zero, is

```math
y_k=R^kq+b a^kR^k(x_0-rq),\qquad k<N .
```

If $`N\ge2`$, equality of the first three bank norms is equivalent to $`x_0=rq`$.

**Proof.** Before delivery $`k`$ the inlet is $`-R^k q`$. In rotating coordinates $`z_k=R^{-k}x_k`$ the recurrence becomes $`z_{k+1}=a z_k+bq`$ with fixed point $`rq`$. Subtract that point and use $`br-a=1`$ in the output. For necessity, $`z_2=(1+a)z_1-az_0`$ gives

```math
\|z_2\|^2+a\|z_0\|^2-(1+a)\|z_1\|^2
 =a(1+a)\|z_1-z_0\|^2 .
```

Equal norms force the fixed point. The converse follows by iteration. □

**Lean · archive** [Matched output](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Rot12Steady.lean#L99-L108) · [Three bank norms](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Rot12Match.lean#L124-L135) · [Initial cost](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Rot12Budget.lean#L41-L67)

With dark outgoing modes the matched cost is $`(r^2+N)\Vert q\Vert ^2`$. Emptying just slot $`k`$ of this preparation produces $`(1+a)R^kq`$ on that delivery and $`a^2R^{k+1}q`$ on the next supplied one, by two substitutions. Depletion alone does not turn off emission.

<a name="paper-def-h15"></a>

#### Selecting a delivery (H15)

An independent pilot $`p_0=(1,0)^{\mathsf{T}}`$ rotates once per pilot turn, $`p_{t+1}=Rp_t`$. Write $`h_t=(p_t)_2`$ and $`[x]_0^1=\min(1,\max(0,x))`$. Select the following control law, evaluated from the present state,

```math
s_t=h_t\big(s(p_t)_1+c h_t\big),\qquad
 f_t=[K_s s_t]_0^1,\quad d_t=f_t(2-f_t),\quad
 Y=(1-d_t)X+d_t UX .
```

Use one fresh H10 element per turn, storing the weight $`d_t`$, with older flags shifted. The available stock is $`n`$ such elements and $`n`$ equal inputs. The pilot stops when this stock of elements runs out. A full flag requires $`d_t=1`$. No equality test enters the interpolation.

<a name="paper-prop-pilot-fixed"></a>

#### Proposition E.2 · Finite triggering and its failure at fixed gain

Let $`\varphi=\arccos(3/4)`$ and $`\nu=\varphi/\pi`$. For $`K_s\ge0`$ all positive controls before turn $`n`$ give full flags precisely when

```math
K_s\ge K_{\min}(n):=
 \max\big(\{0\}\cup\{1/s_t:0\le t<n,\ s_t>0\}\big).
```

Their zero-based indices are $`t_k=\lfloor(k+1)/\nu\rfloor`$ with $`t_k<n`$. The gaps are four or five. No fixed finite gain works for all $`n`$.

**Proof.** We have $`1-d_t=(1-f_t)^2`$, so the gain criterion is exact. Since $`h_t=(-1)^{t+1}\sin(t\varphi)`$, the product $`s_t=h_t h_{t+1}`$ is positive exactly when $`(t\nu,(t+1)\nu)`$ contains an integer. Nonreturn implies $`\nu`$ irrational, and $`4<1/\nu<5`$. This proves the index and gap formulas, including $`s_0=0`$. Irrational rotation gives arbitrarily late returns to a neighborhood of $`(1,0)`$. At these returns $`h_t`$ can be arbitrarily small and nonzero, with $`h_{t-1}`$ and $`h_{t+1}`$ of opposite signs. One adjacent product is positive and at most $`\vert h_t\vert `$, proving the last assertion. □

**Lean · archive** [Gain threshold](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Pilot12Gain.lean#L92-L111) · [Turn gaps](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Pilot12Order.lean#L65-L75) · [Fixed-gain failure](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Pilot12Limit.lean#L90-L113)

Without withdrawal, induction now gives $`X_t=U^{m_t}X_0`$ where $`m_t`$ counts the positive controls strictly before $`t`$. With a matched input the successive full flags deliver $`R^kq`$. A request for $`M\ge1`$ deliveries can therefore be met with $`n=t_{M-1}+1\le5M+1`$. For exact computation set $`u_0^{\mathrm{int}}=0`$, $`u_1^{\mathrm{int}}=1`$ and $`u_{t+2}^{\mathrm{int}}=-3u_{t+1}^{\mathrm{int}}-4u_t^{\mathrm{int}}`$. The equation $`R+R^{-1}=2cI`$ gives $`s_t=7u_t^{\mathrm{int}}u_{t+1}^{\mathrm{int}}/2^{2t+3}`$. This tests all required comparisons as integer inequalities.

| Deliveries | Turns $`n`$ | Weakest turn | $`K_{\min}(n)`$ (rounded) | Least integer |
| --- | --- | --- | --- | --- |
| 100 | 435 | 212 | 348.900988 | 349 |
| 752 | 3 269 | 751 | 2 419.587548 | 2 420 |
| 6 000 | 26 081 | 5 050 | 67 998.600297 | 67 999 |

<a name="paper-sub-divider"></a>

### E.2 · Synchronizing two preparations (H16)

Read the completed pilot tape in chronological order. In the binary regime its full flags select the delivered packets. Prepare a second run with the H4 rows from these packets and a common pause of $`E`$ receiver ticks after each active contact, sufficient for H12 on this finite train. Its base length per block is $`B=4+2E`$. To match the source intervals with an integer number $`m`$ of receiver ticks per pilot turn, choose

```math
m=\lceil B/4\rceil=1+\lceil E/2\rceil,\qquad
 H_k=m(t_{k+1}-t_k)-B .
```

Append $`H_k`$ extra silent ticks at the end of each block with a successor. Use gap four for the terminal fill. The short gap forces $`4m\ge B`$ in a design accommodating both gaps. This bound also suffices since extra silence after settlement affects only ages and supply. The start of block $`k`$ is $`m(t_k-t_0)`$ and its early row is three ticks later. A difference of early-row times thus equals $`m(t_{k+\ell}-t_k)`$. H16 uses the completed source history to choose the second preparation.

**Lean · archive** [Minimal divider](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Link13Divider.lean#L50-L81) · [Source recovery](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Link13Record.lean#L89-L111) · [Joint run](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Link13Experiment.lean#L71-L109)

The measured pulse can itself identify an early row. Twice the squared norm of its two directed amplitudes at injection is $`y=0`$ in silence, $`y_e=4c^6`$ on an early row and $`y_l=4c^2`$ on a late row, with $`y_e+y_l=P`$ for $`q=q_*`$. If $`\vert \widetilde y-y\vert \le\epsilon`$ and $`2\epsilon<\min(y_e,y_l-y_e)`$, then

```math
(2\widetilde y-y_e)(P-2\widetilde y)>0
 \quad\Longleftrightarrow\quad y=y_e .
```

Both factors on an early row are bounded below by $`y_e-2\epsilon`$ and $`y_l-y_e-2\epsilon`$, respectively. Elsewhere one is negative. This gives a uniform monitor gain by taking the reciprocal of the product of those bounds. At $`\epsilon=y_e/2`$ silence and the early row may be indistinguishable. Such a tag observes a pulse already present. It supplies neither the pilot control nor a herald on a second particle.

**Lean · archive** [Tag margin](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Herald12Band.lean#L74-L98) · [Paired tags](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/source12/Herald12Pairs.lean#L98-L114)

<a name="paper-app-joint-update"></a>

### E.3 · A single time-independent update (H17)

Fix $`q=q_*`$ and keep $`E,m`$ as in H16. Use $`m`$ cyclic slots, of which one contains the H14–H15 system and the others are idle. Add two delay lines $`D_e,D_l`$ of lengths $`2,3+E`$, a ballistic field $`X_{\mathrm{rec}}`$ with both inlet stores, a separate outgoing field $`Z`$ and two H12 arrays. Initially the lines, fields and inlet stores vanish. Give each arm a supply of

```math
L=a_A+a_B+m(n+4)+(m-1)
```

ready elements. Every update consumes one per arm, even in silence.

#### Source and withdrawal

Shift the slots forward, applying the pilot update to the returning slot only. In an idle or exhausted slot set $`Y=X`$. Let $`J_0`$ insert a pair into the newest outgoing coordinate of the working vector. Pass the pair $`v`$ to the lines and return the depleted vector $`X_{\mathrm{ret}}`$ to slot zero,

```math
v=J_0^*Y,\qquad X_{\mathrm{ret}}=Y-J_0v .
```

No copy is retained there. All outgoing coordinates stay dark after each withdrawal, since older outputs only shift towards greater ages.

#### Propagation and reception

Let $`S(D,x)`$ prepend $`x`$ and remove the last entry $`[D]`$. The injection uses the two *old* ends. Write $`I_0`$ for insertion at the launch site and $`V_{\mathrm{cap}}`$ for the two capture rotations and protected inlet shifts. Then

```math
D'_e=S(D_e,c^3v), \qquad D'_l=S(D_l,-cv), \qquad f=[D_e]+[D_l],
```

```math
Z'=T_0 Z+I_0(\sqrt{1-\omega}\,v), \quad
 X'_{\mathrm{rec}}=V_{\mathrm{cap}}\big(T_0 X_{\mathrm{rec}}+I_0(f_B,f_A)\big).
```

The directed wire is ordered right, left. The auxiliary field is ordered as the source and has no return coupling. Each arm uses twice the sum of squared amplitudes in its updated inlet store to drive H12. After $`L`$ steps the receiver arrays and their wire freeze. The separate field continues freely. No later event time or index is read by this map.

**Lean · archive** [Withdrawal](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Pulse14Drain.lean#L77-L80) · [Signed rows](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Live14Samples.lean#L87-L96) · [Local receiver](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Step.lean#L78-L88)

#### Proposition E.3 · Balance and the emitted train

For matched nonzero input and $`K_s>0`$, exact source balance $`\Vert X_{\mathrm{ret}}\Vert ^2+\Vert v\Vert ^2=\Vert X\Vert ^2`$ at every update is equivalent to $`K_s\ge K_{\min}(n)`$. Under this bound the transfers for $`q_*`$ are $`R^k q_*`$ at completed updates $`e_k=m(t_k+1)`$, with no others. The two injections follow at $`e_k+2`$ and $`e_k+3+E`$. The sum of squared norms across the entire state equals

```math
1+2n+(r^2+n)\|q_*\|^2+4L
```

at all times, counting each supplied or used element once.

**Proof.** The source deficit is exactly

```math
\|X\|^2-\|X_{\mathrm{ret}}\|^2-\|v\|^2
 =\|X\|^2-\|Y\|^2=d_t(1-d_t)\|UX-X\|^2 ,
```

by orthogonal withdrawal and expansion of the interpolation. Binary controls suffice. Conversely, induct through the loaded pilot turns. If every earlier positive control saturated, the matched bank would write a nonzero pair into a dark head at the next application of $`U`$. Thus $`UX\ne X`$. For $`s_t>0`$, balance forces $`d_t=1`$ since $`K_s>0`$. Otherwise $`d_t=0`$. This closes the induction. Withdrawal leaves the bank and waiting modes unchanged, so the emission formula follows. One turn takes $`m`$ updates.

Since consecutive transfers are at least $`4m\ge4+2E`$ apart, the two line ends never release together. Their removed weight is $`\Vert f\Vert ^2`$. The line inputs and auxiliary output cost $`(c^6+c^2+1-\omega)\Vert v\Vert ^2`$. Both insertions are orthogonal to the propagated fields. Each incoming characteristic at the origin has no earlier injection upstream, and the taps only remove outgoing components. All line ends empty by $`mn+3+E\le L`$. The remaining operations preserve their individual norms. Summing the initial stocks gives the formula. □

**Lean · archive** [Exact balance criterion](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Pulse14Sharp.lean#L120-L123) · [Emission](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Pulse14Rank.lean#L90-L100) · [Total budget](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Live14Total.lean#L80-L91)

Each emitted pair contributes $`3033/2048`$ to the wire and $`1063/2048`$ to the auxiliary field. The dose $`P`$ is twice the first amount. Adding it to the budget would count the wire twice. Further, two pilots commanding zero and full output on the same working vector and ready flag lower the flag inner product by two. The pilot overlap is unchanged and $`\langle X,UX\rangle\le\Vert X\Vert ^2`$. Hence no linear isometry on this direct sum realizes both transitions.

### E.4 · Which records survive the coupling?

Let $`C(j)`$ be the duration of the first $`j`$ rows of the H16 schedule including their pauses. Thus row $`j`$ (numbered from zero) is injected at completed tick $`1+C(j)`$. For $`M>0`$ deliveries the startup shift is $`\delta=e_0-1=5m-1`$. Indeed $`C(4k)=e_k-e_0`$, so translating the H16 early and late injections by $`\delta`$ gives precisely the two H17 dates. The silent rows agree as well. Following the H7 characteristics gives, for the pair $`f`$ injected at completed tick $`s_0`$, the signed value $`f_i`$ at age $`n'`$ at time $`s_0+a_i+n'\le L`$. Consequently, for each arm and $`0\le t\le a_A+a_B+C(4M)`$, the used H17 list at $`\delta+t`$ is the H16 list at $`t`$ followed by $`\delta`$ older ready elements. The reserve covers this interval since $`C(4M)=m(t_{M-1}-t_0+4)`$ and $`t_{M-1}\le n-1`$. To prove the list identity induct on $`t`$. The initial silent prefix leaves every used cell ready. The fresh doses coincide after translation, the additional cells contribute zero mass, and equal old elements receive the same self-contact.

Two regimes therefore recover the finite H6 counts at corrected checkpoints. In both, the source must satisfy Proposition [E.2](#paper-prop-pilot-fixed).

1. Fix $`g=KP\ge1`$, $`\kappa>1`$ and choose $`E`$ large enough for the finite contact list as in Appendix [D](#paper-app-service). Both pilot gaps then leave at least the required settling time.

2. Set $`E=0`$ and take $`\kappa\ge1`$. Write each positive cumulative contact dose as $`jP+x`$, $`0<x<P`$. Strict separation for $`q_*`$ and finiteness allow $`KP\ge1`$ and $`Kx\ge1`$ simultaneously for every such $`x`$ in either arm. If $`h`$ elements are full and all others ready, $`j\le h`$ gives no new excitation. Otherwise $`K(jP+x-(h+1)P)\ge1`$ and the fresh element completes immediately. An increment is at most $`P`$, and repeated doses give no further start. Induction proves the claim independently of flight lengths.

The length is fixed before the supplies and gains are chosen. A single apparatus with bounded resources is not obtained by taking the length to infinity.

**Lean · archive** [Replay](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Replay.lean#L90-L97) · [Live counts](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Counts.lean#L69-L75) · [Large gain](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Gain.lean#L59-L72)

#### Numerical example

Use $`n=26\,081`$, $`K_s=67\,999`$, $`\kappa=2`$ and $`(a_A,a_B)=(10,110)`$. Directed arithmetic at 96 and 192 bits gave the same decisions in both evaluations of each run. All times below count completed updates.

| $`6\,000`$ packets | Divided | Direct |
| --- | --- | --- |
| $`(E,m,g)`$ | $`(7,5,2)`$ | $`(0,1,100\,000)`$ |
| Ready elements per arm | $`130\,549`$ | $`26\,205`$ |
| First three transfers | $`25,45,70`$ | $`5,9,14`$ |
| First three early injections | $`27,47,72`$ | $`7,11,16`$ |
| Full elements $`(A,B)`$ | $`(2999,3000)`$ | $`(2999,3000)`$ |
| Completions later than contact | $`5183`$ | $`0`$ |
| Last completion | $`130\,526`$ | $`26\,194`$ |

At rank three in A, transfer, early injection, reception and completion occur at $`90,92,102,104`$ or $`18,20,30,30`$. With $`g=2`$ and no divider arm A is unsettled at tick $`31`$. Lowering $`K_s`$ by one makes turn $`5050`$ partial in either run. These controls distinguish the two gains.

<a name="paper-sec-echo"></a>

### E.5 · A relative time test

Let $`u=(1,0,0,0)`$ and $`Z_i(t)=z+\Lambda(t,x_i,0,0)`$ be a stationary receiver in a translated Lorentz frame. During funded operation the number of used elements equals $`t`$ by induction, including those used in silence. The observer reads the same $`t`$ as $`\langle Z_i(t)-z,\Lambda u\rangle_L`$. The total normalized dose at the two *separately corrected* checkpoints instead reads the number of delivered blocks. The two clocks advance differently.

In a separate ballistic calibration a mirror at station $`i`$ gives an echo after $`b_i=2a_i`$ ticks by reversal of the characteristic. If a full element of age $`n'`$ is present at receiver time $`t`$ in the H17 comparison interval, $`g\ge1`$, the originating row $`j`$ satisfies

```math
t-b_i/2-n'=\delta+1+C(j).
```

A fresh element stays ready through silence because the previous mass covers the dose up to one unit. Thus a full element must have started at a nonzero sample. Its age fixes the start and $`C`$ is strictly increasing, which proves uniqueness. This recovers the originating row even if the first completion date is unknown.

**Lean · archive** [Row origin](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Record.lean#L61-L100) · [Flight correction](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/live14/Det14Witness.lean#L67-L78)

For rank separation $`\ell`$ put $`d=t_{k+\ell}-t_k`$. Early-tag separations are $`md`$ ticks. The floor formula gives $`d=434`$ or $`435`$ at lag $`100`$, and $`3268`$ or $`3269`$ at lag $`752`$. Under any common positive additive conversion the ratio to a nonzero echo duration is

```math
\frac{\Delta T}{T_{\mathrm{echo}}}=\frac{md}{b_i}.
```

This can be checked with a second optical path. One echo fixes the time per tick $`\sigma=T_{\mathrm{echo}}/b_i`$ only when its duration is independently measured. The two possible gaps at one lag have disjoint error intervals for individual timestamp bounds $`\rho`$ exactly when $`4\rho<m\sigma`$, assuming intact tag order.

**Lean · CL-333** [First return](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-333/5f54d9dc7a904408910a3714a329017b/src/JointEcho.lean#L115-L144) · [Corrected slot](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-333/5f54d9dc7a904408910a3714a329017b/src/EchoReceiver.lean#L138-L144)

Writing $`J(x,y)=(-y,x)`$ gives $`R=cI+sJ`$. The oriented triangular area per pilot turn is $`\tfrac{1}{2}\langle Jp_t,Rp_t\rangle=s/2`$. The corresponding packet area is fixed per delivery even when the turn gaps differ. Identifying a scaled area with energy times duration still permits multiplying durations by any positive factor while dividing the assigned energy by that factor. At the illustrative $`\sigma=1\,\mathrm{ns}`$ the two tag gaps would be $`4,5\,\mathrm{ns}`$ or $`20,25\,\mathrm{ns}`$. Neither continuous schedule with every tag recorded is compatible with the reciprocal herald rates of roughly $`98`$–$`105\,\mu\mathrm{s}`$ from [[3, Table I]](#paper-bib-g). A duty cycle or loss model must also specify which updates advance the phase.

**Lean · archive** [Swept area](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Action13Area.lean#L80-L88) · [Scale freedom](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Action13Scale.lean#L70-L74)

<a name="paper-app-unitary"></a>

## Appendix F · Which parts admit one unitary evolution?

A law can preserve the norm on every trajectory and change the distance between two preparations. We test the same operator on both preparations. Two encodings matter. Adding an identical vector in an orthogonal summand preserves their distance. Tensoring with an identical unit vector preserves their inner product. The two tests below use the corresponding encodings.

### F.1 · One reversible layer of the running apparatus

In H17 let $`P_{\mathrm{s}}`$ insert the two source modes and $`P_0`$ insert the two modes at the field origin. Both are isometries from $`\mathbb{R}^2`$. For the field order $`S(x,y)=(y,x)`$ put

```math
Dv=(-P_{\mathrm{s}}v,\ c^3 P_0Sv,\ -cP_0Sv,\ \sqrt{1-c^6-c^2}\,P_0v),
 \qquad G_{\mathrm{em}}=I-DD^*,\qquad c=-3/4 .
```

The three outgoing fractions are $`729/4096,2304/4096,1063/4096`$. They sum to one, so $`D^*D=2I`$. Consequently $`G_{\mathrm{em}}`$ is a self-adjoint involution. On a working state $`Y`$, two empty output ports and a residual field $`w`$ with $`P_0^*w=0`$, the gate adds $`D(P_{\mathrm{s}}^*Y)`$ to $`(Y,0,0,w)`$. This withdraws precisely the pair that it distributes. Earlier residual packets have moved away from the origin. Induction therefore permits this replacement at every step of the prescribed run. On the active planes the transported complex structure is $`\operatorname{diag}(J,-J,-J,J)`$, since $`SJS=-J`$ for $`J(x,y)=(-y,x)`$. The gate commutes with this structure.

**Lean · archive** [Isometry](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15TGate.lean#L73-L78) · [Inverse](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15TGate.lean#L80-L83) · [Initialized orbit](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15TPatch.lean#L67-L75)

#### Why this does not implement the pilot

Use two fresh H15 starts with the same matched working state for $`q_*`$, positive stock and blank histories. Set the pilot to its free state at index 1 or 4. The overlap is $`4c^3-3c=9/16`$, so the squared separation is $`7/8`$. The first control is negative. At the second, take a gain sufficient for saturation. The requested packets are then zero and $`(1,-1)`$. If the auxiliary inputs have squared distance $`\Delta`$, the squared separation of any projected outputs is at most $`7/8+\Delta`$. The late pair alone requires $`9/8`$, the unsplit packet requires $`2`$, and the packet together with the two orthogonal monitor alternatives requires $`2+4`$. Hence the respective lower bounds on $`\Delta`$ are $`1/4,9/8,41/8`$. These are tests of two initial states. Histories already present at different times on one run need not agree.

#### A receiver test independent of the pilot

Feed either H17 arm, in its propagation mode, with two successive amplitudes $`a,va`$ and zeros thereafter, where $`a^2=3P/8`$ and $`P`$ is the price of one record. The first dose $`2a^2`$ leaves its element ready. The second bank value is $`3P(1+v^2)/4`$. At $`v=\pm1/2`$ the new lamp stays zero. At $`v=1`$ it starts at $`\chi(2-\chi)`$ with $`\chi=\min(1,KP/2)`$. Call its value at a fixed later age $`L`$. Assume sufficient stock through this age.

For a common auxiliary vector the three inputs lie on an affine line before the second capture. Preservation of pairings preserves every affine relation, since the norm squared of its defect expands into pairings. A positive quadratic observation $`y(v)`$ on the resulting states thus satisfies

```math
y(1)+3y(0)=3y(1/2)+y(-1/2).
```

Uniform error at most $`e`$ on the three probes implies $`L\le5e`$, using only $`y(0)\ge0`$. At saturation $`e=1/5`$ is attained by $`y(v)=4v^2/5`$, obtained by squaring the injected coordinate and rescaling. This comparison allows unrestricted positive forms. It neither requires these probes to occur in an H17 run nor constructs a persistent effect.

**Lean · archive** [Pilot bound](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15SBound.lean#L92-L107) · [Receiver bound](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15DSwitch.lean#L88-L93) · [Sharpness](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15Sharp.lean#L101-L116)

### F.2 · Can one read the port without disturbing it?

Suppose every real unit port input and a common pure meter satisfy $`V(\vert \psi\rangle\vert 0\rangle)=R\vert \psi\rangle\vert m_\psi\rangle`$ under one isometry. For two inputs, preservation of inner products gives

```math
\langle\psi,\chi\rangle=\langle\psi,\chi\rangle
 \langle m_\psi,m_\chi\rangle .
```

Nonorthogonal inputs therefore leave identical meter states. Any two orthogonal inputs have a common nonorthogonal intermediate input, so the meter is constant on the family. This argument assumes a pure unchanged output apart from $`R`$. The swap, stored correlations and contrast change of H19 explicitly relinquish that premise.

<a name="paper-sub-prepared"></a>

### F.3 · Prepared control factors (H18)

Use the H10 cell with ready vector $`r`$, armed vector $`h`$ and records $`d_j`$, all orthogonal with squared norm two. On the live subspace generated by $`r,d_1,d_2,\ldots`$ the lamp is $`\Vert Qv\Vert ^2=\tfrac{1}{2}\Vert (I-P_r)v\Vert ^2`$, where $`P_r`$ projects onto $`r`$. This identity would fail on $`h`$, which is invisible to $`Q`$. We write $`F_x`$ for the frozen H10 contact at unit gain. Its complex extension is unitary by reversal of the memory transport and reflections. In particular $`F_0r=r`$, $`F_1r=d_1`$ and both shift the old records up by one age.

Let $`v`$ be a real live cell with half squared norm one and lamp $`\ell`$. Supply $`n`$ factors in the product state $`(a\vert 0\rangle+b\vert 1\rangle)^{\otimes n}`$, $`a,b\in\mathbb{R}`$, $`a^2+b^2=1`$. On sector $`\sigma\in\{0,1\}^n`$ apply $`F_{\sigma_n}\cdots F_{\sigma_1}`$ to the cell. The direct sum of these products is unitary on the entire space. Only the all-zero sector retains any ready amplitude. The summed lamp is therefore

```math
M_n=1-(1-\ell)a^{2n}.
```

In particular $`n=2`$ reproduces the lamp of $`F_{b^2}v`$. When $`b^2=\ell`$ this is the cubic $`\Phi(\ell)=1-(1-\ell)^3`$.

This construction is optimal for the supplied states under exact darkness. Normalize with the half pairing. The reference $`\vert 0^n\rangle r`$ has squared overlap $`(1-\ell)a^{2n}`$ with the prepared input. An effect vanishing on the reference has range orthogonal to it, so its value is at most $`M_n`$. Projection off the reference line attains this bound simultaneously for the whole family. Thus for $`0<\ell<1`$ exactly two matched factors are needed to attain the cubic within this family. Producing those factors from one unknown control and fixed blanks would change a pair of overlaps of modulus $`z\in(0,1)`$ to at most $`z^2`$, even allowing distinct unit environment outputs. The preparation carries additional information.

**Lean · archive** [Cascade](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15Network.lean#L91-L92) · [Two controls](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15Resource.lean#L54-L61) · [Debit](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit15/Unit15Fuel.lean#L74-L83)

<a name="paper-def-h19"></a>

### F.4 · Extracting and recording a transported pair (H19)

Retain the H17 source, delays, propagation and capture. Replace both renewal banks. Let $`f_j=(a,b)`$ be the real signed pair written at zero-based update $`j`$ (completed tick $`1+j`$), including zero rows. With path delays $`a_A,a_B`$, the two captured entries at compensated ages $`a_B,a_A`$ have a common access time $`1+j+a_A+a_B`$. This requires coherent routing to one device. The two access coordinates do not define separated detection events.

Let $`L`$ read these coordinates, $`LL^*=I_2`$. With field $`x`$ and two cell sectors $`y_i`$, put $`v=Lx-(\langle r,y_i\rangle/2)_{i=0,1}`$, using the pairing linear in the second argument. The exchange

```math
(x,y_0,y_1)\longmapsto(x-L^*v,\ y_0+v_0r,\ y_1+v_1r)
```

swaps two orthonormal pairs for the squared norm $`\Vert x\Vert ^2+\tfrac{1}{2}\sum_i\Vert y_i\Vert ^2`$. It fixes their complement. On blank sectors this involution removes the selected pair and produces $`\psi_0=(a\vert 0\rangle+b\vert 1\rangle)r`$. The depleted field is used at the next update. Any removed component would by then have passed the selected age. Induction along the two shifts shows that each subsequent exchange still reads precisely the corresponding $`f_j`$.

**Lean · archive** [Stored row](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Installation.lean#L43-L55) · [Coupled budget](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16AOnline.lean#L164-L168)

<a name="paper-prop-histunit"></a>

#### Proposition F.1 · History and contrast

Let $`s=\sqrt{7}/4`$, $`\rho=-c`$ and choose $`C=F_0\oplus F_{1/4}`$. After $`t`$ internal contacts,

```math
C^t\psi_0=a|0\rangle r+b|1\rangle v_t,\qquad
 v_t=\rho^t r+s\sum_{j=1}^t\rho^{t-j}d_j .
```

For the lamp $`L_t`$, the excited-sector fraction $`S_t`$ and the signal Gram matrix $`G_t`$ one has

```math
S_t=1-\rho^{2t},\quad L_t=b^2 S_t,\quad
 G_t=\begin{pmatrix}a^2&ab\rho^t\\ ab\rho^t&b^2\end{pmatrix},
 \qquad \det G_t=a^2 L_t .
```

**Proof.** The selected partial reflection sends $`r`$ through release to $`\rho r+s d_1`$. Earlier records shift one age and every visit leaves a factor $`\rho`$ on the ready part. Reading the coefficients by age proves the first formula. Orthogonality gives $`\langle r,v_t\rangle/2=\rho^t`$ and the geometric sum of the stored squares is $`1-\rho^{2t}`$. The determinant follows by subtraction. □

**Lean · archive** [Stored amplitude](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Trail.lean#L81-L91) · [Record weight](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Balance.lean#L36-L40) · [Gram entries](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Balance.lean#L54-L64)

In the separate normalized port test $`(a,b)=(c,s)`$ recombine with $`(x,y)\mapsto(cx+sy,cy-sx)`$. The second output is $`cs(v_t-r)`$, of half squared norm $`63(1-\rho^t)/128`$. Thus it goes from zero to $`63/512`$ on the first contact. The off-diagonal entry tends to zero, yet applying $`C^{-t}`$ before recombination restores perfect cancellation at every finite $`t`$.

#### Reading the stored part

A signal-controlled relay would already respond with weight $`b^2`$ at $`t=0`$. Instead put $`P_\perp=I-P_r`$ and apply to the two values of the first marker the involution

```math
(x,y)\longmapsto (P_r x+P_\perp y,\ P_\perp x+P_r y).
```

On $`M\ge1`$ blank markers follow it by the neighbouring permutations $`(i,j)\mapsto(i,j\oplus i)`$ in order. With $`\psi_t=C^t\psi_0`$, the final state is

```math
|0^M\rangle (I\otimes P_r)\psi_t+|1^M\rangle(I\otimes P_\perp)\psi_t .
```

Every single and every joint nonempty set of positive marker tests selects the same second branch. Its weight is $`L_t`$, while the sum of the $`M`$ readings is $`ML_t`$. Assigning residual weight two to each blank and one to each written marker gives an initial account $`2M(a^2+b^2)`$ and debit $`ML_t`$. This account vanishes on a silent input. No independent preload has been discharged.

**Lean · archive** [Single marker](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16FSpread.lean#L57-L60) · [Joint markers](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16FSpread.lean#L62-L66) · [Total marker weight](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Device.lean#L50-L62)

For two row sequences $`f,f'`$ let $`X_i,X'_i`$ denote their remaining fields and $`z_j,z'_j`$ the archive entries by exchange tick, including the initial silent ticks. The pairings obey

```math
\langle X_i,X'_i\rangle +\tfrac{1}{2}\sum_{j<i}\operatorname{Re}\langle z_j,z'_j\rangle
 =\sum_{j<i} f_j\cdot f'_j .
```

Indeed, at every step the new row occupies an empty port, and the exchange moves exactly the pairing lost by the field into the archive. This accounting starts with empty fields. It imposes no pairing identity on the source switch.

**Lean · archive** [Row pairing](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16AOnline.lean#L145-L153) · [Archive weight](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Installation.lean#L57-L60) · [Installation budget](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Installation.lean#L62-L65)

### F.5 · Retaining or removing the control

While the signal is retained, $`S_{3t}=\Phi(S_t)`$ by cubing the complement. But $`\Phi(x)/x=1+(1-x)+(1-x)^2`$ decreases strictly on $`(0,1)`$, so $`L_{3t}<\Phi(L_t)`$ for $`0<b^2<1`$ and $`t\ge1`$. Even on the excited sector equality of weights does not identify cell states. At $`t=1`$ the coefficient of $`d_2`$ after three visits is $`\rho s`$, whereas one renewal of $`v_1`$ leaves $`s`$ at that age.

**Lean · archive** [Cubic shortfall](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Triple.lean#L79-L93) · [Age test](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Ages.lean#L32-L45)

<a name="paper-prop-readycost"></a>

#### Proposition F.2 · Sharp cost after removing the signal

Compare $`r`$ with $`\alpha r+\beta d_1`$ for $`\alpha,\beta>0`$, $`\alpha^2+\beta^2=1`$. Take the tensor product with the same unit auxiliary vector, allowing arbitrary internal correlations, and apply any common sequence of unitaries. Let $`p_0,p`$ be the two readings of a single normalized effect. Then

```math
p_0\ \ge\ \bigl(\max\{0,\alpha\sqrt p-\beta\sqrt{1-p}\}\bigr)^2 .
```

In particular $`p_0=0`$ forces $`p\le\beta^2`$. For $`p\ge\Phi(\beta^2)`$ the minimum is $`\bigl(\alpha\sqrt{1-\alpha^6}-\beta\alpha^3\bigr)^2`$.

**Proof.** The joint overlap remains $`\alpha`$. Cauchy–Schwarz for the effect and its complement gives $`\alpha\le\sqrt{p_0p}+\sqrt{(1-p_0)(1-p)}`$, the binary fidelity inequality [[13]](#paper-bib-fc). Write $`p_0=\sin^2 u`$, $`p=\sin^2 v`$ with $`u,v\in[0,\pi/2]`$. Then $`\vert v-u\vert \le\arccos\alpha`$, giving the bound. At the cubic target set $`d=\alpha^3`$, $`g=\sqrt{1-d^2}`$. Projection onto the transported line of $`(\alpha g-\beta d)r+(\beta g+\alpha d)d_1`$, tensored initially with the common auxiliary, gives amplitudes $`\alpha g-\beta d`$ and $`g`$. Their squares attain the two desired values. □

**Lean · archive** [Trade-off](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16LCubic.lean#L38-L54) · [Sharp target cost](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16LCubic.lean#L80-L97) · [Removed signal](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/unit16/Unit16Removed.lean#L40-L54)

For initial fractions $`7/16`$ and $`3/4`$ the respective minima are approximately $`0.160758`$ and $`0.150408`$. They refer to a normalized ready-cell test. A conversion to a dark-count rate would require event times and an empirical calibration.

<a name="paper-app-reserve"></a>

## Appendix G · An independent preload and the infinite inlet

The following comparison uses the full finite-norm space over $`\Omega`$. It has no established state identification with the H19 bank. Throughout this appendix $`E(x)=\Vert x\Vert ^2`$. A release is an increase of squared norm in specified outgoing modes. A Hamiltonian interpreted as physical work would require a further argument.

### G.1 · Two preloads at the same linear port

Use coordinates $`(a,b)`$ in the order reserve, signal, and write

```math
a'=ca+sb,\qquad b'=cb-sa,\qquad
 b'^2-b^2=a^2-a'^2,\qquad (c,s)=(-3/4,\sqrt{7}/4).
```

Rotating each H18 control before its contact gives $`M_n=1-(1-\ell)(a')^{2n}`$ for normalized factors. On a ready cell the one-factor reading is $`b'^2`$. A separate experiment starts with an empty reserve and pumps the port once with unit signal. This gives reserve amplitude $`s`$. The two experiments have different silent controls.

| Preparation | $`a`$ | $`b`$ | $`b'`$ | $`b'^2`$ | $`a'^2`$ |
| --- | --- | --- | --- | --- | --- |
| H18 port | $`c`$ | $`0`$ | $`-cs`$ | $`63/256`$ | $`81/256`$ |
| H18 port | $`c`$ | $`s`$ | $`0`$ | $`0`$ | $`1`$ |
| H18 port | $`c`$ | $`-s`$ | $`-2cs`$ | $`63/64`$ | $`1/64`$ |
| After one pump | $`s`$ | $`0`$ | $`-s^2`$ | $`49/256`$ | $`63/256`$ |
| After one pump | $`s`$ | $`3/4`$ | $`-1`$ | $`1`$ | $`0`$ |
| After one pump | $`s`$ | $`-3/4`$ | $`1/8`$ | $`1/64`$ | $`63/64`$ |

In each zero-input test the preload is held fixed without renormalization. The port leaks. In fact, compare a given signal with zero signal after the same preparation. Subtract the signal energy and the cumulative silent output from the cumulative signal-run output. By conservation this excess equals the difference between the two remaining reserve energies, silent minus driven. Each subsequent silent turn multiplies both by $`c^2=9/16`$. The early excess tends to zero.

**Lean** [Pumped port](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/PortDischarge.lean#L347-L384) · [Cumulative output](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/PortAfterglow.lean#L211-L235)

### G.2 · A return with feedback from arbitrarily deep modes

Choose a fixed set of arms. Let $`W_j`$ be the orthonormal inlet modes, $`V_0`$ the arrival slot, and $`V_j`$ for $`j\ge1`$ the outgoing modes in order of age. Write $`i,h,y`$ for the current slot, bank and return amplitudes. In this subsection $`h`$ is a scalar. In this appendix $`\mathcal{T}`$ denotes the linear return. One round shifts the inlet toward the slot and the older records outward. With $`\alpha^2+\beta^2=1`$, $`\beta\ne0`$, its two successive rotations read

<a name="paper-eq-bankreturn"></a>

```math
w=\alpha h-\beta y,\qquad y'=\beta h+\alpha y,\qquad
 f=\beta w+\alpha i,\qquad h'=\alpha w-\beta i.
\tag{G.1}
```

The new $`V_1`$ amplitude is $`f`$. These coefficients belong to the return, independently of the preceding binary port. For $`x_n=\mathcal{T}^nx`$ set $`X_n=h_n^2+y_n^2`$ and $`D_n=\sum_{k<n}i_k^2`$. With $`f_k`$ the amplitude written on step $`k\to k+1`$, one obtains

```math
i_{j+1}=\langle W_j,x\rangle,\qquad
 X_n+\sum_{k<n}f_k^2=X_0+D_n .
```

The first formula follows by transporting the slot backwards. The second sums the Pythagorean identities of the two rotations.

<a name="paper-lem-bankdecay"></a>

#### Lemma G.1 · Decay with a nonempty exterior

For every full input of finite norm, $`X_n\to0`$. In particular, if every fresh output vanishes, both the initial active energy and all inlet amplitudes vanish.

**Proof.** With zero inlet, two consecutive output amplitudes determine the active pair. Indeed $`f=\beta w`$ gives $`w`$ and hence $`h'=\alpha w`$. The next output determines $`\alpha h'-\beta y'`$ and thus $`y'`$. Invert the first rotation to obtain $`(h,y)`$. This linear inverse is bounded, so the two outputs remove at least a fixed positive fraction of $`X_n`$. The active energy decays geometrically after any last input.

Let $`P_l`$ project orthogonally onto the closed span of the inlet modes $`W_j`$ for $`j\ge l`$ and put $`T_l=I-P_l`$. By Bessel's inequality, $`\Vert P_lx\Vert ^2=\sum_{j\ge l}\vert \langle x,W_j\rangle\vert ^2\to0`$. Hence $`T_lx`$ has an eventually empty inlet. The active amplitudes of $`\mathcal{T}^nx`$ and $`\mathcal{T}^n T_lx`$ differ in Euclidean norm by at most $`\Vert P_lx\Vert `$, uniformly in $`n`$. Choose $`l`$ first and then let $`n`$ grow. If every $`f_k=0`$, the balance gives $`X_n=X_0+D_n`$, proving the last assertion. □

**Lean** [Tail bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/FullReturn.lean#L127-L134) · [Occupied inlet decay](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/FullReturn.lean#L136-L154)

#### Effective loss of a phase term

Take $`W_{n+1}+tW_n`$. After $`n+1`$ rounds this is $`W_0+tV_0`$. An observable preserving the two separate cone sectors has zero cross term, so it reads the sum of the two individual quadratic values. Two rounds later the fresh amplitude is $`\alpha-\alpha\beta^2 t`$ by [(G.1)](#paper-eq-bankreturn). The coherent square differs from the sum of the separate squares by $`-2\alpha^2\beta^2t`$. For $`\alpha t\ne0`$ this is nonzero. Thus a regional restriction can lose interference even though the same evolution subsequently exposes it.

**Lean** [Recovered phase term](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/TailCoherence.lean#L123-L138)

### G.3 · A reversible switch specified by the state

Let $`L_0,L_1,L_2`$ be orthonormal modes fixed by $`\mathcal{T}`$ and orthogonal to the port and its two arms. Write $`\lambda,u`$ for the amplitudes on $`L_0,L_2`$. Before each return rotate the pair $`(\lambda,h)`$ by

```math
C(q)=\frac1{1+q^2}\begin{pmatrix}1-q^2&-2q\\2q&1-q^2\end{pmatrix},
 \qquad q=ui,\qquad F(x)=\mathcal{T}\bigl(C(ui)x\bigr),
```

where $`C`$ acts identically on the orthogonal complement. The plane and the function $`q`$ are extra apparatus choices. No trigger time is supplied. The contact preserves $`u,i`$, so one can undo $`\mathcal{T}`$, read $`q`$ and apply $`C(-q)`$. This proves reversibility and the rotation gives norm conservation.

Let $`x_n=F^nx`$, $`Z_n=\lambda_n^2`$ and $`A_m(z)=\sum_{j=1}^m\langle V_j,z\rangle^2`$. The inlet sequence is unchanged. For all $`x,n`$,

<a name="paper-eq-reservoiraccount"></a>

```math
Z_n+X_n+A_n(x_n)=Z_0+X_0+D_n .
\tag{G.2}
```

Indeed, the rotation preserves $`Z+h^2`$, and the return writes $`f`$ while advancing each old amplitude one age. In particular $`\langle V_{j+1},x_{k+1+j}\rangle=f_k`$. The record is protected at its moving age. A fixed observation window can lose it.

**Lean** [Inverse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/RadiativeContact.lean#L76-L90) · [Balance](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveLedger.lean#L87-L95) · [Protected output](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveLedger.lean#L57-L67)

<a name="paper-prop-preload"></a>

#### Proposition G.2 · Discharge of an independent preload

Set $`R=rL_0+uL_2`$ and $`x=R+tW_d`$, $`d\ge0`$. Then $`F(R)=R`$ and

```math
\lim_{n\to\infty} A_{n+1}(F^{d+2+n}x)
 =t^2+r^2\frac{4u^2t^2}{(1+u^2t^2)^2}.
```

If $`ut=1`$ the $`L_0`$ amplitude is zero from round $`d+2`$ on, while the reference retains energy $`u^2`$.

**Proof.** Before the pulse reaches the slot at round $`d+1`$, every contact is the identity. At that round $`i=t`$ and $`h=y=0`$. The contact sends the bank amplitude to $`2utr/(1+u^2t^2)`$ and leaves $`r(1-u^2t^2)/(1+u^2t^2)`$ in $`L_0`$. No further inlet follows. Lemma [G.1](#paper-lem-bankdecay) removes the remaining active energy in the limit. The earlier fresh outputs were zero, so [(G.2)](#paper-eq-reservoiraccount) gives the stated band and limit. □

**Lean** [Trigger](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveDischarge.lean#L114-L124) · [Radiation limit](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveDischarge.lean#L144-L152) · [Discharge](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveDischarge.lean#L179-L210)

At fixed $`u`$ the released fraction tends to zero with $`t`$. At $`ut=1`$ the pairing with $`R`$ falls from $`r^2+u^2`$ to $`u^2`$. Thus the switch changes the squared separation from $`t^2`$ to $`t^2+2r^2`$. For $`r\ne0`$ it cannot itself be a common unitary. A second test uses the local oscillator value $`\lambda^2+\langle L_1,x\rangle^2`$, with the second coordinate unchanged. Its decrease is exactly the transferred charge. Every positive quadratic readout on an additive preparation $`B+vH`$ satisfies $`y(t)+y(-t)-2y(0)\ge0`$. The remaining oscillator value instead has second difference $`-2`$ times the transferred charge. Approximation on these three inputs with absolute error $`e`$ thus requires a transfer at most $`2e`$.

#### What a second pulse can reveal

Take successive slots $`t,\pm t`$ with $`ut=1`$. The first contact leaves $`\lambda=0`$ and $`y=\beta r`$, independently of the second sign. The second contact sets the intermediate bank amplitude to zero. Equation [(G.1)](#paper-eq-bankreturn) gives $`f=-\beta^3r\pm\alpha t`$. The difference of the two weights, minus sign first, is $`4\beta^3r\alpha t`$ at every subsequent storage age. It can therefore matter which relative phase was invisible before arrival.

Even reading four future slots $`(i_{n+1},\ldots,i_{n+4})`$ at every step through $`m`$ need not predict a discharge. Compare $`R+tW_{m+4}`$ with $`R+tW_{m+5}`$. Both histories are zero. For $`ut=1`$ the charge amplitudes at $`m+6`$ are $`0`$ and $`r`$, with energies $`0`$ and $`r^2`$, respectively. Conversely, after a matched pulse choose a waiting time with $`Z+X\le\varepsilon`$ by Lemma [G.1](#paper-lem-bankdecay). An extra inlet tail of energy $`\delta`$ arriving only afterwards leaves all earlier records intact. Summing [(G.2)](#paper-eq-reservoiraccount) from that time bounds the later $`Z+X`$ plus all subsequent emission by $`\varepsilon+\delta`$. This limits possible recharging without providing a recharging mechanism.

**Lean** [Three inputs](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/Res17Hamilton.lean#L133-L147) · [Second pulse](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/Res17Reference.lean#L149-L158) · [Hidden delay](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/Res17Delay.lean#L81-L97)

#### A bound uniform in time

If $`x=R+v`$ and $`E(x)\le M`$, put $`Q_b=\beta^2`$. For all $`n`$,

<a name="paper-eq-quietcost"></a>

```math
Z_0-Z_n\le X_n+A_n(x_n),\qquad
 2Q_b\bigl(X_n+A_n(x_n)\bigr)\le[6Q_b+(16Q_b+64)M^2]E(v).
\tag{G.3}
```

For the first inequality use [(G.2)](#paper-eq-reservoiraccount). For the second, write $`h^+,\lambda^+`$ for the intermediate amplitudes. The rotation gives $`h^+-h=ui(\lambda+\lambda^+)`$, so $`\vert h^+-h\vert \le2M\vert i\vert `$. Completing the square in $`h`$ yields

```math
4Q_b\big((h^+)^2-h^2\big)\le Q_b^2h^2+(16Q_b+64)M^2i^2.
```

Also $`\beta h'=\alpha f-i`$ gives $`Q_b^2(h')^2\le 2Q_b(f^2+i^2)`$. Substituting into the one-step balance for $`X`$ bounds the increase of $`4Q_bX+Q_b^2 h^2`$ plus $`2Q_b f^2`$ by $`[6Q_b+(16Q_b+64)M^2]i^2`$. Sum in time and use $`X_0+D_n\le E(v)`$ by orthogonality. This is stability of the specified observables against perturbations of the entire initial state. It gives no thermal lifetime.

**Lean** [Uniform bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveStability.lean#L164-L188) · [Weak input](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveStability.lean#L239-L271)

### G.4 · How much can a common isometry obtain from the tail?

Fix two full inputs $`X,Y`$, write $`\Delta=X-Y`$, and allow any common pairing-preserving map $`U_n`$ and any finite outlet width $`m_n`$ at each observation. If $`A_{m_n}(U_n X)\to p`$ and $`A_{m_n}(U_nY)\to p_0`$, then

```math
\sqrt p\le\|\Delta\|+\sqrt{p_0}.
```

Indeed, use the triangle inequality on the band projection, contractivity and distance preservation, then take limits. Equivalently one can bound $`zp\le z(1+z)E(\Delta)+(1+z)p_0`$ for every $`z>0`$ by completing a square. Thus for $`p_0=0`$, $`p=r^2+t^2`$ and $`E(T_l\Delta)\le t^2`$, Pythagoras requires

```math
E(P_l\Delta)\ge r^2.
```

Reproducing the entire post-contact squared distance $`t^2+2r^2`$ on a common projection would require at least $`2r^2`$ instead. For fixed $`X,Y`$ and $`r\ne0`$ either output requirement is incompatible with the retained bound $`E(T_l\Delta)\le t^2`$ at sufficiently deep cuts, since $`E(P_l\Delta)\to0`$. The cut is chosen before the maps or widths. A common preload provides no initial difference. Neither threshold silence with positive occupation nor an unbounded work observable satisfies the same hypotheses.

**Lean** [Distances](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/PairBudget.lean#L62-L77) · [Hidden cost](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/PairBudget.lean#L86-L100) · [Band projection](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/VanishingDark.lean#L67-L77) · [Fixed tail](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/VanishingDark.lean#L154-L166)

### G.5 · Why the observation horizon matters for a different contact

Rotate $`(L_0,L_1)`$ instead of $`(L_0,\text{bank})`$ with the same $`C(ui)`$ and a unit reference. This resting meter does not radiate into the bank. For consecutive path parameters $`a,b\ge0`$, the input $`(b-a)/(1+ab)`$ rotates the meter through $`2(\arctan b-\arctan a)`$. Taking $`a=j/N`$, $`b=(j+1)/N`$ gives a quarter-turn from $`N`$ pulses of total energy at most $`1/N`$. On the radiating bank the same preparation obeys [(G.3)](#paper-eq-quietcost) for all times. Hence the choice of coupled plane affects even the possibility of a weak trigger.

One can put infinitely many such turns into a *single* finite-energy state. Inlet block $`a`$ occupies indices $`j=2^a-1,\ldots,2^{a+1}-2`$. Group $`k`$ comprises blocks $`a=2^k-1+i`$ for $`0\le i<2^k`$. Within that block subdivide $`[i/2^k,(i+1)/2^k]`$ into $`2^a`$ equal pieces and use the preceding input formula on each piece. Each pulse has magnitude at most $`2^{-k-a}`$. The first weighted moment $`\sum_j(j+1)\vert \langle W_j,x\rangle\vert ^2`$ costs at most $`2^{1-2k}`$ per block and $`2^{1-k}`$ per group. The total is at most four, so the series defines a fixed inlet vector. Each group rotates the meter through another quarter-turn. With zero initial slot and meter $`(r,0)`$, its second squared coordinate alternates between $`0`$ and $`r^2`$ at times $`\tau_k=2^{2^k-1}`$. Cutting at $`l=\tau_{2k}-1`$ leaves the meter unchanged through time $`l+1`$ and dark thereafter, whereas the full meter reaches $`r^2`$ at $`\tau_{2k+1}`$. The initial cut error tends to zero.

Conversely, for a unit meter and unit reference suppose $`\sum_j(j+1)^2\vert \langle W_j,x\rangle\vert ^2\le M`$. At every time the angular discrepancy is bounded by twice the sum of the omitted absolute amplitudes, since $`\vert \arctan v\vert \le \vert v\vert `$. Cauchy–Schwarz and $`\sum_{j\ge l}(j+1)^{-2}\le 2/(l+1)`$ bound the squared meter discrepancy by $`8M/(l+1)`$. The first example and this sufficient condition concern a chosen coherent inlet and a resting meter. They supply no derivation of the radiative contact from H19.

**Lean** [Fixed state](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/SparseWorld.lean#L66-L97) · [Second moment](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/UniformMeter.lean#L77-L86)

<a name="paper-app-extensions"></a>

## Appendix H · Observation windows and further tests

### H.1 · How a gap changes a lag

If every update occurs but its herald is retained independently with probability $`h`$, the true distance between two retained indices $`\ell>0`$ apart is the waiting time to the $`\ell`$th success. The last trial succeeds and the preceding $`m-1`$ trials contain $`\ell-1`$ successes. Thus for the stationary phase average

```math
G_{\mathrm{kept}}(\ell)=\sum_{m=\ell}^\infty
 \binom{m-1}{\ell-1}h^\ell(1-h)^{m-\ell}G_{BA}(m).
```

The two mean marginal frequencies remain $`1/2`$. This formula divides expected frequencies. It does not take the expectation of a ratio of finite counts.

| $`h`$ | Rotating H6 · 100 | Rotating H6 · 752 | Independent, same weights · 100 | Independent, same weights · 752 |
| --- | --- | --- | --- | --- |
| 1 | 0.029406 | 0.001592 | 0.500282 | 0.500000 |
| 0.9999 | 0.038449 | 0.071064 | 0.504825 | 0.533191 |
| 0.999 | 0.119674 | 0.618122 | 0.545970 | 0.810225 |
| 0.99 | 0.776840 | 1.002438 | 0.893213 | 0.999759 |
| 0.56 | 0.999837 | 1.000000 | 1.000000 | 1.000000 |

For each true lag, split the circle at the endpoints of the B set in Appendix [A](#paper-app-arithmetic) and the translated A set on the target parity. Testing one interior point per interval gives the intersection length. The table is a numerical evaluation of the resulting series. Losing one update in a thousand can move the lag-752 ratio from $`0.0016`$ to about $`0.62`$.

#### Timestamp assignment

Suppose calibrated checkpoints are at least $`B`$ ticks apart and every timestamp lies within $`\epsilon`$ ticks of its proper checkpoint. If $`2\epsilon<B`$, the corresponding intervals are disjoint. With no additions or losses this recovers all pairs. In a separate variably padded H12 schedule of $`6\,000`$ packets, the 42 pairs at lag 100 span 555–563 ticks and the three pairs at lag 752 span 4,209–4,212 ticks. Using only tick five after each block start retains 12 and zero pairs. The indices are unchanged. The observation rule has changed. A detector jitter quoted as a width does not by itself give a worst-case bound.

**Lean · archive** [Timing windows](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/clock11/Clock11Gate.lean#L45-L58) · [Paired observations](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/clock11/Clock11Gate.lean#L108-L118)

### H.2 · A clock contrast without a time unit

A separate register calibration [[2]](#paper-bib-studies) uses the phase orbit $`z_k=(c+is)^k`$. Write $`z_k=x+iy`$. Feed the two lobes $`x+y,x-y`$ to registers with common quadratic coefficient $`G>0`$. Their difference is $`C_k=4Gxy=2G\operatorname{Im} z_{2k}`$. The signed comparison of the two quadratures is $`q_k^{\mathrm{clk}}=-G(x^2-y^2)=-G\operatorname{Re} z_{2k}`$. The storage step leaves these readings invariant with age. The signed value is lost if one retains its square only.

Read phases $`k,k+1,k+3,k+4`$ at times $`\tau_1,\ldots,\tau_4`$, giving $`X_j=C_{k_j}+b+d\tau_j`$ with common unknown offset and slope. Suppose the time ratio $`\zeta=(\tau_3-\tau_2)/(\tau_4-\tau_1)`$ is known and lies in $`(0,1)`$. Then

<a name="paper-eq-clk"></a>

```math
(X_3-X_2)-\zeta(X_4-X_1)
 =-(1-\zeta/4)\,v\,q_{k+2}^{\mathrm{clk}},\qquad v=4\operatorname{Im}z_2=-3\sqrt{7}/2 .
\tag{H.1}
```

Indeed, the difference at symmetric phase distances $`l`$ about $`k+2`$ equals $`-4\operatorname{Im}z_{2l}\,q_{k+2}^{\mathrm{clk}}`$ by complex multiplication. The outer difference is $`2\operatorname{Re}z_2=1/4`$ times the inner one. Subtraction cancels the affine drift and the remaining coefficient is nonzero. Any positive affine change of the time coordinate preserves $`\zeta`$. This is a result for four phase-related preparations, with known phases. It supplies no oscillator frequency in SI units.

**Lean** [Quadratures](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PhaseRead.lean#L39-L63) · [Symmetric readings](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockDrift.lean#L32-L49) · [Drift removal](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatio.lean#L94-L105)

#### Recovering the sign from timing data

Write $`X=X_3-X_2=r+\zeta H`$, $`Y=X_4-X_1=r/4+H`$, with $`r=-v q_{k+2}^{\mathrm{clk}}`$ and $`H=d(\tau_4-\tau_1)`$. Equation [(H.1)](#paper-eq-clk) gives $`(1-\zeta/4)r=X-\zeta Y`$. If the ratio changes to $`\zeta'`$, the same differences admit $`r'=r+\delta`$, $`H'=H-\delta/4`$ whenever

```math
(1-\zeta'/4)\delta=(\zeta-\zeta')H .
```

For example, $`X=15/32`$ and $`Y=1`$ give opposite signs at ratios $`3/4`$ and $`1/4`$. The ambiguity concerns the two differences. Raw stamps on a common positive affine time coordinate supply the ratio when the outer span is nonzero. A joint first return from two mirrors alone does not supply that coordinate. A quarter-turn mirror changes a nonzero incoming cell ([CL-321](#paper-app-clmap) and partial study [CL-333](#paper-app-clmap)).

**Lean** [Ratio bias](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatioBias.lean#L78-L97)

**Lean · CL-333** [Opposite signs](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-333/5f54d9dc7a904408910a3714a329017b/src/EchoAmbiguityNative.lean#L34-L49) · [Time stamps](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-333/5f54d9dc7a904408910a3714a329017b/src/EchoCalibration.lean#L70-L74) · [Mirror disturbance](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-333/5f54d9dc7a904408910a3714a329017b/src/EchoReceiver.lean#L81-L85)

The ordered time tags in [F, §8](https://github.com/antaris82/CNNA-Research/blob/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a/CNNA_Paper_F_EN.tex) and the comparison of regional clocks in [H, §§9–10](https://github.com/antaris82/CNNA-Research/blob/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a/CNNA_Paper_H_EN.tex) require additional data. A sign measured here on one transmitted mode cannot supply an offset between two stations or a conversion to seconds.

### H.3 · A rational check of the bright interval

For Proposition [7.1](#paper-prop-rates) compute $`(u_j,v_j)`$ as in Appendix [A](#paper-app-arithmetic). In a seven-block window the exact weights are

```math
w_i(k-j)=\frac{1}{2}\left(1+\frac{u_j(1-t^2)+2t\sqrt{7}\,v_j}{1+t^2}\right).
```

To enclose them independently let each occurrence of $`t`$ range over the two endpoints $`-901/10000,-899/10000`$ and bound $`\sqrt{7}`$ between adjacent multiples of $`10^{-22}`$ by integer squaring. On this interval $`t^2`$ is monotone, the denominator positive, and each independent endpoint choice bounds one factor. Take the smallest and largest corner values for each $`j`$. For $`j=6,\ldots,0`$ apply the early and late increments in order, stopping just before the last late one. On an interval of excesses the extrema of $`u+(1-[3u/2]_0^1)^2`$ occur at endpoints or at included points from $`\{0,4/9,2/3\}`$. Round the lower bound down and the upper bound up to multiples of $`10^{-18}`$ at each step. This yields

```math
b_{\mathrm{early}}\ge 928343734419/10^{12},\qquad
 w_i(k)\ge991947361400/10^{12}.
```

The lower bounds alone certify the strict final inequality. The accompanying calculation uses integer and rational operations for these comparisons.

### H.4 · A late choice of measurement

Consider the optical question in a delayed-choice arrangement [[11]](#paper-bib-j). Let $`(l_j,r_j)`$ denote orthogonal path pairs, with $`p_j=\vert l_j\vert ^2+\vert r_j\vert ^2`$, $`\sum p_j=1`$ and equal path weights $`p_j/2`$ before the switch. Full collection includes all modes contributing to this normalization. Open paths give $`1/2`$ each. A late balanced recombination with phase $`\vert z\vert =1`$ maps the pair to $`(z l_j+r_j,r_j-z l_j)/\sqrt{2}`$. Expanding both squares on a selected set $`S`$ gives

```math
I_\pm(S)=\frac{P_S\pm\operatorname{Re}(z\Gamma_S)}2,\qquad
 P_S=\sum_{j\in S}p_j,\qquad \Gamma_S=2\sum_{j\in S}l_j\overline{r_j}.
```

The earlier state is common to both choices. With $`l_j=r_j`$ throughout, full collection and $`z=\pm1`$ give deterministic single-port weights. At H6 unit prices these settings leave the credits unchanged. For any fixed credits $`r,t\in[0,1)`$ the split $`((1-r+t)/2,(1+r-t)/2)`$ makes the available balances equal. Thus any instrument allowing all splits has a setting at which the two counters make the same decision. Perfect contrast does not guarantee exclusive marks for arbitrary changes of setting.

**Lean · archive** [Upstream state](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/dot8/DotDelayedChoice.lean#L55-L57) · [Interference](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/dot8/DotDelayedChoice.lean#L174-L181) · [Path tags](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/dot8/DotDelayedChoice.lean#L284-L296)

### H.5 · More than two outputs

Splitting one H6 arm with credit $`r`$ equally into $`n`$ subarms and assigning credits $`(r+j)/n`$ preserves its total count at every time. For $`X=W+r`$, write $`\lfloor X\rfloor=nq+l`$, $`0\le l<n`$. Exactly $`l`$ of the quantities $`\lfloor (X+j)/n\rfloor`$, $`0\le j<n`$, are $`q+1`$ and the others $`q`$. Thus their sum is $`\lfloor X\rfloor`$. Starting the two rotating arms with credits $`1/4,3/4`$ avoids every tie and gives one mark per block. Splitting one arm as above realizes the same property for $`n+1`$ outputs through coordinated preparation.

**Lean · archive** [Rational ledger](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/many8/ChannelIdentity.lean#L32-L45) · [Rational marks](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/many8/ChannelIdentity.lean#L47-L55)

For contrast let three fixed positive doses $`a_i`$ sum to one, with $`1,a_1,a_2`$ rationally independent. For any initial credits each pair of residuals is uniformly distributed on the unit square. The proof uses the same geometric sums as in Appendix [A](#paper-app-arithmetic) for each nonconstant Fourier mode on the two-torus. Pair frequencies are $`a_i a_j`$. The third residual is determined by the first two modulo one, so boundaries of the sets with $`m`$ marks are finite unions of line segments. Their frequencies $`p_m`$ exist. The mean is one by telescoping. Counting simultaneous pairs gives

```math
p_0=p_2+2p_3,\qquad S=\sum_{i<j}a_i a_j=p_2+3p_3,\qquad
 1-p_1=2S-3p_3\ge S>0.
```

Thus complementary total dose does not generalize the two-arm theorem to arbitrary partitions. Neither family describes the grouping of several physical hits into a reaction channel.

### H.6 · The rotation seen by three different probes

The oscillator, polarization and phase comparisons in [[1]](#paper-bib-log) [[2]](#paper-bib-studies) concern a specified plane. Here are the algebraic identifications that enter the instrument.

#### The oriented port

For the possible extensions of the plane use the algebraic comparisons of [C, §§6–8](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/CNNA_Paper_C_EN.tex). To compare a full time group and regional observables one must additionally identify a common domain, as in [G, §§5–6](https://github.com/antaris82/CNNA-Research/blob/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a/CNNA_Paper_G_EN.tex). The following test uses only the oriented plane.

Write $`J(x,y)=(-y,x)`$. A normalized oscillator step on a real position–momentum plane with this quarter turn has the same matrix $`R=cI+sJ`$ when sampled at angle $`\pi-\varphi`$. In particular $`z_{t+2}+z_t=2c z_{t+1}`$ for its successive states, since $`R+R^{-1}=2cI`$. The oriented area of a unit pilot step is $`\langle Jz_t,z_{t+1}\rangle/2=s/2`$. For the ordered product $`R=(2P_1-I)(2P_2-I)`$ of two line reflections, subtraction of the reversed product gives

```math
4[P_1,P_2]=R-R^{-1}=2sJ .
```

For example take $`P_2`$ along the first axis and $`P_1`$ at half the rotation angle. Thus the normalized commutator gives the infinitesimal rotation generator on this plane. On a null screen take the ray generated by $`(1,1,0,0)`$ and form its Lorentz orthogonal complement modulo the ray. Representatives $`(0,0,x,y)`$ have the Euclidean metric after sign reversal. The rotation generator in the last two coordinates acts there by the same $`J`$. Neither identification fixes a time between samples.

**Lean · archive** [Oscillator](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Action13Plane.lean#L107-L110) · [Commutator](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Action13Area.lean#L67-L69) · [Screen](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Rot13Synthesis.lean#L38-L45)

#### A quadratic probe

The reflections $`F(x,y)=(x,-y)`$ and $`G_1(x,y)=(y,x)`$ square to the identity and anticommute. Hence $`(d_1F+d_2G_1)^2=(d_1^2+d_2^2)I`$, the Euclidean Clifford relation. In complex coordinates this operator is $`C_d v=d\overline v`$, where $`d=d_1+i d_2`$. With $`\zeta=c+is`$, direct multiplication gives $`RC_d=C_{\zeta^2 d}R`$. The quadratic coordinate $`(x+iy)^2`$ therefore sees twice the angle. At fixed oriented step, the three measurements $`w_A(k), w_B(k), w_B(k+1)`$ recover $`x_ky_k`$ by §[2](#paper-sec-carrier). Equality of the resulting complex squares gives equality of the ports up to joint sign. Exchanging the reflection order conjugates the pilot from $`(1,0)`$. Its powers in each channel and the pilot products $`h_th_{t+1}`$ remain unchanged, while the oriented area reverses sign.

**Lean · archive** [Quadratic read](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Rot13Readout.lean#L51-L57) · [Rays](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Rot13Readout.lean#L77-L94)

#### A spin lift

In the quaternion basis $`(1,\mathbf{i},\mathbf{j},\mathbf{k})`$ put $`u=(1+\sqrt{7}\,\mathbf{i})/\sqrt{8}`$. Then $`u^2=c+s\mathbf{i}`$. Conjugation by $`u`$ takes $`\mathbf{j}`$ to $`c\mathbf{j}+s\mathbf{k}`$ and $`\mathbf{k}`$ to $`-s\mathbf{j}+c\mathbf{k}`$ by the quaternion multiplication rules. Both $`u`$ and $`-u`$ give this rotation.

**Lean · archive** [Half angle](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Rot13Lift.lean#L63-L73) · [Spin action](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/link13/Rot13Hamilton.lean#L56-L59)

For completeness, in a Zorn matrix convention for the split octonions put

```math
Z(a,v)=\begin{pmatrix}a&-v\\v&a\end{pmatrix},\qquad v\in\mathbb{R}^3 .
```

In this convention the diagonal entries of the product of two general blocks $`(a,x;y,b)`$ and $`(d,h;k,e)`$ are $`ad+x\cdot k`$ and $`be+y\cdot h`$, and the off-diagonal entries are $`ah+ex-y\times k`$ and $`dy+bk+x\times h`$. Substitution gives

```math
Z(a,v)Z(d,w)=Z(ad-v\cdot w,\,aw+dv+v\times w).
```

This is precisely the quaternion product. The lift therefore stays inside an associative subalgebra, even in this larger representation. It supplies neither a helicity measurement nor a new source of amplification.

<a name="paper-app-index"></a>

## Appendix I · Assumptions and clocks

The identifiers below refer to the instrument definitions. They do not form one conjunction. The right column points to the construction or the test where each enters.

| Key | Specified input or operation | PDF p. |
| --- | --- | --- |
| H1 | Residual orientation and quadratic preparation at cutoff $`j`$. | [4](#paper-def-h1) |
| H2 | Fixed rotation $`R`$ on two real packet coordinates. | [4](#paper-def-h2) |
| H3 | Prepared alternating marker with a phase reference. | [5](#paper-def-h3) |
| H4 | Two signed writes into orthogonal ages, preceded by two silent rows. | [5](#paper-def-h4) |
| H5 | Divide the two-copy squared norm by $`P`$ to read dose. | [5](#paper-def-h5) |
| H6 | Maximal integer subtraction at specified prices and credits. | [6](#paper-def-h6) |
| H7 | Fixed taps on a line with two directed modes per site. | [21](#paper-def-h7) |
| H8 | A monotone folded laboratory chart with unit speed bound. | [21](#paper-par-fold) |
| H9 | An illustrative conversion of ticks and distances. | [22](#paper-par-si) |
| H10 | Loaded cell, controlled reflection, release and ageing. | [7](#paper-def-h10) |
| H11 | One fresh cell per arm per tick, with excess control. | [8](#paper-def-h11) |
| H12 | Renew every old cell from its own projected weight. | [8](#paper-def-h12) |
| H13 | Hold new input until the previously started cell is full. | [8](#paper-def-h13) |
| H14 | Matched source bank and synchronized equal supplies. | [28](#paper-def-h14) |
| H15 | Independent rotating pilot and gain-dependent source control. | [28](#paper-def-h15) |
| H16 | Use a completed flag tape to schedule a second run. | [29](#paper-sub-divider) |
| H17 | Couple pilot, source, lines, field, inlets and two local arrays. | [29](#paper-app-joint-update) |
| H18 | Unitary control from explicitly supplied product factors. | [33](#paper-sub-prepared) |
| H19 | Exchange of an actual arriving pair with a joint coherent memory. | [33](#paper-def-h19) |

### Index conventions

| Index | What advances it |
| --- | --- |
| Block or rank $`k`$ | One delivered packet. The first is zero. In the coupled source, several pilot turns can elapse between ranks. |
| Row $`j`$ | One intended writer sample. In Appendix [B](#paper-app-stations) the completed ticks are $`4k+1,\ldots,4k+4`$. Appendix [E](#paper-app-source) indexes rows from zero, at $`1+C(j)`$ before translation. A contact is a deposit on an active row. |
| Turn $`t`$, slot | One pilot step. A slot is a position in the cyclic source of length $`m`$. The loaded slot returns after $`m`$ updates. |
| Tick, raw step, update | One application of the specified running map. Silent ticks advance transport and receiver supply. A round in the separate return model is one application of its own step. |
| Age | Number of shifts since capture. The first stored inlet entry has age zero. A freshly written cell component is labelled $`d_1`$. |
| Lag $`\ell`$ | Difference of original packet indices. A lag on retained heralds has a random physical span under independent deletion. |

#### Symbols with a fixed role

$`T`$ is the total dose of one packet, $`P`$ converts writer units, and $`P_i`$ is the counter price in arm $`i`$. The early fraction is $`\eta`$. The pilot uses $`K_s`$, the receiver uses $`g`$ and self-contact uses $`\kappa`$. An independent herald retention probability is denoted by $`h`$ only in the sampling calculation. The letter $`h`$ in the cell basis denotes the armed vector. Appendix [G](#paper-app-reserve) uses local notation for the separate carrier problem.

### What has been proved in Lean?

This index concerns the numbered mathematical results of edition `PE-20261229-R3.1`. **Lean** names the part covered by formal statements in the source map. **Paper** names an argument or extension given here. **Check** denotes a finite calculation. No tag certifies a physical interpretation or a line-by-line equivalence of prose and code.

| Result | Scope and additional inputs |
| --- | --- |
| 2.1 | **Lean.** Recovery of the scale from three one-arm readings and the two-reading ambiguity for the specified port. |
| 3.1 | **Paper.** Complementary doses with $`P_A=P_B=T`$, empty ledgers and no endpoint ties. **Lean.** Calibrated benchmark, tie exclusion and count law. |
| 4.1, 4.2 | **Lean.** Finite matching and coupled source, transport and local service for the supplied stocks and gains. **Check.** Example dates. |
| 6.1 | **Lean.** Fixed-split alternation. **Paper.** Any deletion on the original indices. **Check.** Published totals and a sampling model. |
| 7.1 | **Paper.** The fixed-instrument rate argument. **Check.** Rational enclosures for the seven-step test. |
| A.1, A.2 | **Lean.** Price rigidity and the two short-lag limits. **Paper.** One-sided return argument in A.1. |
| C.1, C.2 | **Lean.** Finite realization and recurrent gaps. **Check.** Numerical onsets for selected settings. |
| D.1 | **Paper.** Positive lower density of surplus for the stated gain range. **Lean.** Renewal and particular overcount witnesses. |
| D.2 | **Lean.** Settled floors at both contacts, finite service and prepared pauses under the respective hypotheses. |
| D.3 | **Lean.** Full-orbit rate for native quadratic data. **Partial.** Common pause. **Paper.** General gain range and separation. See the distinctions below. |
| E.1–E.3 | **Lean.** Source matching, finite triggering, fixed-gain obstruction and the coupled balance. **Paper.** Physical identification of tags and echo would require a calibrated chart. |
| F.1, F.2 | **Lean.** Recorded history, contrast and sharp ready-response bounds for the stated inputs. **Paper.** Effect formulation by Cauchy–Schwarz. |
| G.1, G.2 | **Lean.** Decay and debit for the separate return model. **Paper.** Equivalent inlet truncation by Bessel's inequality. No work calibration. |

#### Frequency in D.3

For $`K,G`$ of type `Quad` with $`\kappa=\mathrm{eval}(K)>1`$ and $`g=\mathrm{eval}(G)\ge1`$, the [full mean](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitingMean.lean#L117-L123) and the [two-sided rate](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitRate.lean#L146-L205) hold for each arm and contact. For arbitrary real gains the native comparison assumes an exact code and a mean on the specified parity. A uniform exact coding principle for arbitrary gains implies the limited principle of omniscience. The analytical statement retains its wider scope.

For the distinction between an actual code and a general decision rule see [B, the calibrated real read](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/CNNA_Paper_B_EN.tex). The broader comparisons of counting protocols in [F, §7](https://github.com/antaris82/CNNA-Research/blob/a5f9732f06d71de07c5cc2b79b9cd3726c12cb77/evidence/chatgpt/cnna-papers-fgh-r2-de54793a/CNNA_Paper_F_EN.tex) use the block index of Proposition [A.2](#paper-prop-lags), with exactly the first silent block removed. The local service tick in Appendix [D](#paper-app-service) is a separate index.

#### Common pause in D.3

[CL-325](#paper-app-clmap) tests completion after $`d`$ renewals. A cell born full needs $`d=0`$ under H12. H13 holds it for one tick. With any starts, $`D_{13}=\max\{1,D_{\min}\}`$, and without starts both vanish. [CL-325](#paper-app-clmap) gives a logarithmic lower bound and an affine upper bound for the completion schedule. Its [separation criterion](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3LinearPause.lean#L414-L417) equates a logarithmic upper bound on dyadic horizons with an inverse-polynomial lower bound on every positive start excess. The native separation estimate is open. The analytical upper bound uses Corollary 6 of [[12]](#paper-bib-ow).

<a name="paper-app-clmap"></a>

### Which statements do the CL numbers identify?

A CL number identifies an entry in the project change log. Select a number to open the corresponding Lean statement at the pinned revision. The short links beside each argument give the surrounding results. The same entry can cover several studies.

| Entry | Location | Status | What the cited result establishes |
| --- | --- | --- | --- |
| [CL-313](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0264/LiveDischarge.lean#L144-L152) | §5.3, G | Integrated | A prepared charge can radiate into protected outgoing ages. The limit concerns squared norm. |
| [CL-321](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatioBias.lean#L78-L97) | H.2 | Integrated | A change of the fitted time ratio changes the recovered contrast. |
| [CL-324](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitRate.lean#L146-L205) | D.3 | Integrated | The waiting indicator has a full-orbit mean and a two-sided tail estimate for quadratic gains. |
| [CL-325](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3LinearPause.lean#L414-L417) | D.3 | Partial | The dyadic logarithmic upper bound is equivalent to an inverse-polynomial floor on positive excesses. The floor remains open in Lean. |
| [CL-327](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/9382bbf47798449e8beb9ac331cde739/src/SecondContactBank.lean#L50-L63) | §5.3 | Partial | A funded second rotation leaves a nonzero reserve. |
| [CL-327](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-327/df8d8a43c5a64691b76c95d468c348e2/src/H17Wiring.lean#L73-L82) | §8 | Partial | A separate study rules out one fixed wiring for two specified late rows. It leaves stateful receivers open. |
| [CL-328](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/SiblingCapture.lean#L174-L184) | §5.3 | Integrated | A write to a sibling lane retains a signed record at increasing age. |
| [CL-329](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0265/TwoCycle.lean#L153-L157) | §5.3 | Integrated | A prepared donor supplies another operation. The second signed record depends on the donor amplitude. |
| [CL-330](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/StabilityReload.lean#L54-L70) | §5.3 | Integrated | A finite-horizon stability estimate includes the accumulated pilot and inlet mismatch. |
| [CL-331](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedIdentifiability.lean#L40-L48) | §5.3 | Partial | Two equal-energy preparations pass the same second threshold test. The sign of the debit distinguishes them. |
| [CL-331](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L142-L143) | §6.4 | Partial | Ordered pairs have a limiting joint law on the ideal train. A finite installation covers scheduled pairs. |
| [CL-332](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0266/EnergyExchange.lean#L54-L61) | §5.3 | Integrated | The local graph energy lost at contact equals the bank gain under the stated conditions. |
| [CL-333](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-333/5f54d9dc7a904408910a3714a329017b/src/EchoAmbiguityNative.lean#L34-L49) | H.2 | Partial | Two time differences admit opposite signs of contrast when the time ratio is unknown. |

#### Reading the status

Integrated entries have proofs in the native project. For a partial entry, the link opens a result in the indicated study and the wider task remains open. The two entries for CL-327 refer to different versions of the study. A positive debit, a threshold crossing and a localized detector click are three different tests.

#### Where the analytical argument enters

In Proposition [D.3](#paper-prop-waitinglaw) the native frequency estimate fixes a threshold before averaging. A common pause instead depends on the smallest positive excess up to the horizon. The [conditional bound](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-325/4d61f641c4eb4cc5bc7aca11bc313d22/src/D3ActualPauseBand.lean#L109-L127) uses separation as a hypothesis. The native [schedule theorem](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3Schedule.lean#L190-L226) assumes both separation and sufficiently close returns. The paper derives separation from the algebraic estimate [[12, Cor. 6]](#paper-bib-ow).

<a name="paper-sec-refs"></a>

## Sources and scope of verification

**Edition PE-20261229-R3.1.** The [R2 archive](https://github.com/antaris82/CNNA-Research/tree/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype) identifies the starting text. The inline links distinguish integrated results at [revision d78726ea](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) from individual candidate studies. The historical log [[1]](#paper-bib-log) and studies [[2]](#paper-bib-studies) retain their own dates. The Lean 4.35.0 links point to native code without Mathlib. Each label names the specific part supported by the linked statement.

#### Contributions

Jan Seeck is the editor. OpenAI systems including Sol, Astra and Dot contributed formalizations. Claude and Dot reviewed the R3 changes. Their reports and the replies are collected in [review 106](https://github.com/antaris82/CNNA-Research/issues/106). This revision awaits independent review.

## References

<a name="paper-bib-log"></a>

**[1]** J. Seeck (ed.). *From mode weights to detector records*. CNNA Paper E, [research log and study files, e43c4db4](https://github.com/antaris82/CNNA-Research/tree/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype). Review snapshot.

<a name="paper-bib-studies"></a>

**[2]** CNNA Paper E. [Reservoir and return](https://github.com/antaris82/CNNA-Research/tree/acdaca406e29d364f2032593118a9eb1d71076fd/knowledge/reports/PAPER_E/omega_reservoir) and [comparison studies, acdaca40](https://github.com/antaris82/CNNA-Research/tree/acdaca406e29d364f2032593118a9eb1d71076fd/knowledge/reports/PAPER_E/omega_comparison). Separate study snapshot.

<a name="paper-bib-g"></a>

**[3]** T. Guerreiro, B. Sanguinetti, H. Zbinden, N. Gisin and A. Suarez. *Single-photon space-like antibunching*. [Phys. Lett. A **376**, 2174–2177 (2012)](https://doi.org/10.1016/j.physleta.2012.05.019). Count data in [arXiv:1204.1712](https://arxiv.org/pdf/1204.1712), Table I.

<a name="paper-bib-ns"></a>

**[4]** A. Neumaier and T. Stör. *Measurement in a Laplacian Quantum Universe*. [Entropy **28**, 1265 (2026)](https://doi.org/10.3390/e28111265). Sections 4.2–4.5.

<a name="paper-bib-n"></a>

**[5]** A. Neumaier. [*Universal quantum physics*](https://arnold-neumaier.at/ms/univQP.pdf). Supplementary manuscript, 16 November 2026. Sections 7.2, 9.1 and 9.2.

<a name="paper-bib-da"></a>

**[6]** V. D'Auria, O. Morin, C. Fabre and J. Laurat. *Effect of the heralding detector properties on the conditional generation of single-photon states*. [arXiv:1206.0824](https://arxiv.org/pdf/1206.0824), Eqs. (10)–(14).

<a name="paper-bib-bo"></a>

**[7]** D. Bonneau et al. *Fast path and polarisation manipulation of telecom wavelength single photons in lithium niobate waveguide devices*. [arXiv:1107.3476](https://arxiv.org/pdf/1107.3476), Fig. 1(b).

<a name="paper-bib-br"></a>

**[8]** G. Brida et al. *An extremely low-noise heralded single-photon source: a breakthrough for quantum technologies*. [arXiv:1301.2090](https://arxiv.org/pdf/1301.2090), p. 5.

<a name="paper-bib-ka"></a>

**[9]** F. Kaneda et al. *A time-multiplexed heralded single-photon source*. [arXiv:1507.06052](https://arxiv.org/pdf/1507.06052).

<a name="paper-bib-shafi"></a>

**[10]** K. Muhammed Shafi et al. *Multi-bit quantum random number generator from path-entangled single photons*. [EPJ Quantum Technol. **10**, 43 (2023)](https://doi.org/10.1140/epjqt/s40507-023-00200-2).

<a name="paper-bib-j"></a>

**[11]** V. Jacques et al. *Experimental realization of Wheeler's delayed-choice GedankenExperiment*. [Science **315**, 966–968 (2007)](https://doi.org/10.1126/science.1136303).

<a name="paper-bib-ow"></a>

**[12]** J. Ouaknine and J. Worrell. [*Effective Positivity Problems for Simple Linear Recurrence Sequences*](https://www.cs.ox.ac.uk/james.worrell/simple-eff.pdf), Corollary 6, p. 11.

<a name="paper-bib-fc"></a>

**[13]** C. A. Fuchs and C. M. Caves. *Mathematical techniques for quantum communication theory*. [arXiv:quant-ph/9604001](https://arxiv.org/pdf/quant-ph/9604001) (1996), Sec. 2.
