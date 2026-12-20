# A phase quadrature becomes a programmed native energy read, but not a record

## 1. Synthesis on an evolving compact set

Fix a real self-adjoint contraction $A$ (in particular either quadrature of the gap $d$), an error $\epsilon>0$, and a compact collection $\mathcal K$ of unit states of the completed carrier, e.g. $\{U(t)e: |t|\le T\}$. This is a fixed horizon, not a simultaneous approximation in operator norm. A finite real coordinate span $F$ of actual Ω edge units with projection $Q_F$ can achieve $\sup_{x\in\mathcal K}\|(I-Q_F)x\|<\delta$ by strong convergence and compactness. Equivalently first use the regional estimate then the finite block/coordinate approximation on that compact set. All selected edge units have a common ancestor.

The effect $E_F=Q_F(I+A)Q_F/2$ on $F$ is a positive contraction. Diagonalize it in a real orthonormal basis $v_i$ of $F$, with eigenvalues $0\le \lambda_i\le1$. Select distinct actual edge units $f_i$ inside a chosen descendant cone of a vertex $b$ and $h_i$ outside it, distinct from $F$. All the finitely many selected sites can be addressed inside one sufficiently large tree, with a different cone for the output test. An isometry on $F$ is specified by
$$
Vv_i=\sqrt{\lambda_i}f_i+\sqrt{1-\lambda_i}h_i.
$$
Extend to a real orthogonal map on the finite span of these edges and a finite connecting set of edges, fixing its complement. Ensure determinant $+1$ by choosing the orientation of an unused extension axis (add another actual edge if necessary). No auxiliary tensor factor or independent oscillator is needed. The input state is close to $F$; the unused input components are controlled by $\delta$, not postulated to form an initialized physical memory.

Every such special orthogonal finite matrix is a finite product of planar rotations. Along the connected edge graph a rotation between two edges can be routed by a finite sequence of quarter-turns on adjacent edges, conjugating the desired rotation and undoing the routing. [MIX](../transport/MIX.md) synthesizes each adjacent rotation strongly by positive words of actual native turns, and isometric telescoping gives strong convergence for the finite product $W$ to $V$. On a finite-dimensional input span convergence is uniform on its unit ball. All addresses (including the selected intermediate sites) can be kept inside the finite connecting tree; the actual higher arities needed by the synthesis can exceed the widths required for energy capture. This proof asserts no economical or monotone word length, and no new proof of MIX.

For actual harmonic sector $P_{b,p}$ with sufficiently large $p$, its action on each $f_i$ tends to $f_i$ (the edge expansion in MIX, or the row contrast comparison in REGIONAL), and each $h_i$ is orthogonal to that cone exactly. Thus $P_{b,p}V|_F$ approximates the map sending $v_i$ to $\sqrt{\lambda_i}f_i$, in finite-dimensional operator norm. In particular for $y=Q_F x$ the ideal output squared energy converges to $\langle y,E_F y\rangle$. For contractions $A$, $\|x\|\le1$, $\|y\|\le1$, use the two-term quadratic estimate $|\langle x,(I+A)x/2\rangle-\langle y,(I+A)y/2\rangle|\le2\delta$. Unitarity and projection contractivity give $|\|P W x\|^2-\|P W y\|^2|\le2\delta$. The other two errors, from $W-V$ on $F$ and $P_{b,p}$ on the output span, can each be made arbitrarily small. Therefore
$$
\boxed{\sup_{x\in\mathcal K}\big|\,2\|P_{b,p}W x\|^2-1-\langle x,A x\rangle\,\big|<\epsilon.}
$$
This is a fixed finite native word and a single actual sector read for one quadrature, uniformly on a specified time window. In particular the word does not depend on the unknown time within that window. Both quadratures require separate programs; this does not assume they can both be measured on the same unaltered preparation. The diagonalization is a classical specification of a finite target and its angles; the native synthesis is an existence approximation on real states, not a constructive kernel extraction or an autonomously selected sequence. The output energy equation is not a Born rule. Infinite-in-time uniform approximation by one fixed word and this supported read is ruled out: the real unitary $W$ is a finite product of turns. Each letter fixes the orthogonal complement of the sum of its finitely many sector supports, and hence its change to $U(t)x$ has norm tending to zero by sector dispersal. By telescoping, so does the full word's change. The final fixed region therefore has vanishing energy, whereas the target nonzero gap oscillates. A family of successively adapted programs is required.

## 2. Information cost of a repeatable native write

Let $T$ be one actual finite word, $P$ any actual native sector and $R=I-P$ its residual map. With the original real energy pairing $B$,
$$
B(x,y)=B(PTx,PTy)+B(RTx,RTy),\qquad
\|PTx-PTy\|^2\le\|x-y\|^2.
$$
These are exact on the native completed carrier. If a proposed record encodes two alternatives in orthogonal $P$ directions,
$$
\|PTx\|^2+\|PTy\|^2\le\|x-y\|^2.
\tag{2}
$$
The native Lean draft [RegionalWriteDraft](RegionalWriteDraft.lean) checks the split and orthogonal-record bound using a literal schedule of actual turns, not a stipulated matrix. For the conditional group with $\|K\|\le2$, initial unit $x$, and distinct times $t,s$, $\|U(t)x-U(s)x\|\le2|t-s|$. Thus a common word mapping close phases into orthogonal records would force the sum of record energies to be at most $4|t-s|^2$. If both records must have energy at least $\eta>0$, then $|t-s|\ge\sqrt{\eta/2}$. This pertains to a **common** read operation; externally choosing a different write word by the input time is leaving the original question. Orthogonal nonzero-amplitude records cannot encode a continuous time coordinate at fixed resolution/amplitude by the same direct-sum isometric write.

The energy split is also an obstruction to undisturbed exact recording. If the record components are orthogonal and the residuals identical, equality holds in (2). If both full input states are orthogonal, unit records are possible in principle; we have not established their spontaneous formation in the Ω response. More generally, a separate tensor-product nondemolition recorder with fixed initial probe, preserving each pure input, would obey $\langle x,y\rangle=\langle x,y\rangle\langle r_x,r_y\rangle$, so nonorthogonal inputs cannot acquire distinct normalized records. This last comparison is not a native tensor factor assumption; (2) is the same-carrier result used here.

## 3. What is still missing

The gap read has two real quadratures, and the proposed word can convert either one into an actual regional energy read. The word is an intervention, however, and its output is not shown to remain invariant under later global dynamics. Indeed stationary regional storage fails under that group. Recovery/renewal of a deliberately erased gap coherence, a self-selecting switch, durable discrete records and exactly one outcome remain open. No experiment or irreversible instrument is derived, and no Lorentzian time is implied. A next target is a response-controlled coupling that creates an approximately invariant record orbit, rather than a fixed projector or a prescribed program, and a quantitative test of whether it can replenish coherence without importing a reference from outside the carrier.
