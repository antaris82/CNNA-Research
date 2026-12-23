# Rotation from a uniformly prepared source

Import **Rot12Lock** for all nine modules. The namespace is **CNNA.PaperESource**. The only direct imports outside this extension are **SixArmInput**, **CellLinear** and **Trajectory**. Throughout, $D(v)=v_1^2+v_2^2$ for a real mode pair. Indices start at zero.

## What is prepared

The initial state is a single vector in the existing Ω energy space. Its source bank has two real coordinates $x$, the output tape is empty, and the first $n$ incoming pairs all equal $-q$. Every subsequent incoming pair is zero. The initial data contain no list of rotated angles, arm weights or decisions. A common direction, simultaneous loading and a finite supply of equal-energy pairs remain assumptions. The main construction works for any $q$. The long-lag predictions use the earlier choice $q=(1,-1)$.

The actual iterations use the same operator for every $n$. Select the two input lanes of the six-arm site as the two tracks of the existing cell layer. Before the collision, a uniform layer rotates all waiting pairs one place or more behind the mouth. The step at the mouth consists of the two six-arm outlet operations and the same rotation on the surviving bank. Each previously written output moves one slot. The rotation $R$ is the existing adjacent-foil response at index zero. This uses a specific coupling between the source and waiting modes. The choice of this coupling and its synchronization are additional apparatus hypotheses.

For branch index $b$ write $a=\mathrm{cl104A}(b)$ and $\beta=\mathrm{cl104Beta}(b)$. The outlet already gives $a^2+\beta^2=1$ and $0<a<1$. If $u_j$ are the waiting pairs including the mouth $u_0$, the following coordinate equations are proved for the full step, on arbitrary ambient vectors.

$$
x'=R(ax-\beta u_0),\qquad y_0'=\beta x+a u_0,\qquad
u_j'=R u_{j+1},\qquad y_{j+1}'=y_j .
$$

[Rot12Layer](Rot12Layer.lean) permutes the site's six mode labels and proves that the infinite layer preserves the energy pairing and does not change the bank, mouth or output tape. [Rot12Machine](Rot12Machine.lean) proves linearity, preservation of the pairing and two inverse identities for the combined step. The scalar $r$ in the machine structure satisfies $\beta r=1+a$. The step does not use this scalar. It packages the unique matched initial amplitude with the apparatus. The proof **exists_machine** obtains its existence for every site, root and branch. No division at a possibly zero amplitude is required.

## Why the charge is fixed

For $0\le k<n$ the mouth is $-R^kq$ by induction. In the rotating frame $v_k=R^{-k}x_k$, the first two updates of a uniformly fed bank satisfy $v_{k+1}=a v_k+\beta q$. The identity

$$
D(v_2)+aD(v_0)=(1+a)D(v_1)+a(1+a)D(v_1-v_0)
$$

forces $v_1=v_0$ when the three bank energies coincide. Hence $(1-a)v_0=\beta q$ and $v_0=rq$. The converse also holds. This is a local calibration criterion involving only bank energies. The proof of necessity uses no specified outgoing signal. [Rot12Match](Rot12Match.lean) proves the identity and **steady_iff** on the original state.

[Rot12Steady](Rot12Steady.lean), **steady_source**, takes any initial vector with $n\ge2$ equal input pairs and the three equal bank energies. All $n$ outgoing pairs then satisfy

$$
y_k=R^kq,\qquad D(y_k)=D(q).
$$

Here $y_k$ denotes the newly written output of step $k$, read at slot zero immediately after that step. Earlier tape values may be arbitrary. [Rot12Source](Rot12Source.lean) constructs the calibrated initial state for every $n$, proves **present**, **absent**, **sustained** and **emitted**, and identifies the output with **PaperEPrototype.turn** including both signs. The reservoir energy and the energy stored per round are accounted for in [Rot12Budget](Rot12Budget.lean). At every time the total energy of the explicitly prepared state equals $(r^2+n)D(q)$. The matched source spends one whole incoming pair per step. A fixed finite supply cannot sustain a nonzero constant output indefinitely.

## Starting away from balance

Even the initial bank calibration can be relaxed for the amplitudes. [Rot12Lock](Rot12Lock.lean), **output_error**, gives at $k<n$, for any initial bank $x$ and the same uniform input,

$$
D(y_k-R^kq)=\beta^2 a^{2k}D(x-rq).
$$

The discrepancy contracts because both runs have the same forcing and the bank multiplies its difference by $aR$. In **relaxation** and **from_dark**, the right side tends to zero as $k$ increases on a family of finite supplies with at least $k+1$ pairs, including preparations with zero initial bank. A small late amplitude error need not undo an early change of the balance of a counter. These theorems alone cannot transfer the normalized coincidence limits to a cold start.

## A missing pair is observable

[Rot12Gap](Rot12Gap.lean) sets the $k$th input pair to zero in the calibrated state. Earlier outputs are unchanged. If the next pair is supplied, ordinary operation gives

$$
y_k=(1+a)R^kq,\qquad y_{k+1}=a^2R^{k+1}q.
$$

For positive input norm the two energies strictly bracket the nominal value. The first step beyond the end of the supply has the same excess. A silent inlet does not imply a silent output. Deleting a herald from the log while the apparatus advances is a different perturbation.

[Rot12Hold](Rot12Hold.lean) checks a second operation, the existing paired lateral shift. It is an invertible isometry, preserves the bank, shifts the waiting pairs without turning them, advances all earlier outputs and moves the mouth to a new output. For an empty mouth this new output is zero. Choosing between these two operations using a physical trigger is a separate dynamical question. [The binary control](Contact12Adaptive.lean) implements the selection under an additional interaction law. The two isometries alone give no proof that an input-dependent choice is itself one linear isometry.

The source operator supplies one pair per collision. Converting that pair to the four rows of an instrument block, providing silent transport rounds, associating a trigger with each actual update and assigning a duration in seconds each require their own bridge. None follows from the uniform supply condition.
