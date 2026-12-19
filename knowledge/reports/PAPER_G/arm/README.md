# A common oscillator domain and the limits of finite response

Unsealed native proofs for CL-184–186, based on `787a63622f4aa3d77fc100022eed3864adac1792`. The [joint index](../joint/sources.tsv) fixes the source hashes. See [LEAN.log](LEAN.log) for named axiom queries and the [joint replay](../joint/README.md) for all declarations.

## 1. Which operators exist on one domain?

Fix a pin $p$ and a legal `FFLateralSite` $g$. For instance the repository provides `cl104WitnessSite`. Use the real named energy completion $H_p$, its pairing $B$ and its energy $E(x)=B(x,x)$. Write $X_j$ for `ffLateralOut p g j`. These unit modes are orthogonal. Use $C_k$ for the native linear span of the modes $j<k$, with $C_0$ containing just zero. The [existing ladder](../../../../PHASE_III/Phase3_0201/FoilO6LateralLadder.lean), [weighted windows](../../../../PHASE_III/Phase3_0201/FoilO6WeightedWindow.lean) and [window readout](../../../../PHASE_III/Phase3_0201/FoilO6WindowReadout.lean) already provide the edge action, square gains and stabilization of the finite bracket. Stabilization of a difference of products alone would leave the individual factors undetermined.

[GO6CoreDraft](GO6CoreDraft.lean) constructs $D$ from triples $(k,x,x\in C_k)$ modulo equality of $x$. Its injective read into $H_p$ realizes the union of the $C_k$. For arbitrary real weights $w_j$, each of the two windows individually agrees on $C_k$ with every enlargement. Induction on the support certificate reduces this assertion to the mode action and linearity. Each output lies in $C_{k+1}$. These two facts give endomorphisms of the **same** domain without choosing a least support. In `act`, false raises and true lowers.

$$
U X_j=w_j X_{j+1},\qquad L X_0=0,\qquad L X_{j+1}=w_j X_j.
$$

The image is closed under addition and scaling, with linear action on reads. Passing to a common window for a pair of inputs proves $B(Ux,y)=B(x,Ly)$. This is an identity of forms. For the existing weight prescription $w_j=\sqrt{(j+1)r}$ with supplied $r\geq0$, both compositions can be evaluated one window higher. Their difference on $D$ is

$$
(LU-UL)x=r x.
$$

For $r>0$ each weight is apart from zero. If $Lx=0$, pairing with $X_j$ annihilates the coefficient of $X_{j+1}$, by cancellation of $w_j$. Finite support extensionality gives $x=B(X_0,x)X_0$. The converse follows from the lowering rule. Conversely, repeated raising with inverse scalar rescaling reaches every mode, so the lowest mode is algebraically cyclic for this action (`cyclic_vacuum` in the next file). At $r=0$ the square gains vanish, so the argument by cancellation is unavailable.

The squared gains are also forced **conditionally** by the chosen weighted shift ansatz and the scalar bracket. Testing at zero gives $w_0^2=r$. At the next indices subtraction gives $w_j^2-w_{j-1}^2=r$, hence $w_j^2=(j+1)r$ by induction. The reduction from the operator identity to this scalar recurrence is analytical here. The induction from the recurrence is already native in `ff_o6_ladder_gain_forced`. It selects neither a sign for each weight nor an absolute scale or a physical clock.

## 2. Which actions have finite representatives?

[GFiniteResponseDraft](GFiniteResponseDraft.lean) uses `p3jbBlockDyad` and the actual buffer words to form the two oriented edges. Finite weighted sums represent each window on all of $H_p$ (`window_realized`). A word of length $m$ applied rightmost first increases support by at most $m$. Thus for every word and every $k$, **one** response product at any cutoff $l\geq k+m$ is exact on **all** of $C_k$, including superpositions. The allowance is sufficient and need not be optimal.

For the converse test, a single expression maps each energy ball into some energy ball. Induct over the expression, using projection contraction, $E(x+y)\leq 2E(x)+2E(y)$, square scaling and composition. For $r>0$ the energy of $U X_j$ and of $L X_{j+1}$ is $(j+1)r$, exceeding any given bound for a suitable $j$. For either shift $T$ we obtain

$$
\forall f\in A_p\quad\exists x\in D\quad E(x)=1,\qquad E(fx)<E(Tx).
$$

Here $A_p$ is the R181 quotient of finite response expressions. The witness may depend on $f$. Exact finite tests and failure of a fixed representative are therefore compatible.

## 3. Which state survives restriction?

[GArmStateDraft](GArmStateDraft.lean) compares these windows with the [exterior character](../state/README.md) $W_p$. The actual outgoing sector projection fixes $D$ pointwise, just as the unit does. Their character values are zero and one. Consequently a prescription depending only on the action on $D$ cannot recover $W_p$ on the algebra. This test needs no assumption that every algebra element preserves $D$.

Let $K_k=L_k U_k-U_k L_k$ in $A_p$. Multiplicativity gives $W_p(K_k)=0$ at every cutoff. For $r\geq0$ and each fixed $x\in D$ the action is eventually $K_k x=r x$. For $r\geq0$ the two-index test `mode_window_order` gives

$$
B(X_j,K_k X_j)=
\begin{cases}
r & j<k,\\
0 & j>k,\\
-jr & j=k>0.
\end{cases}
$$

The empty window separately gives zero at $(0,0)$. For $r>0$, first taking $k$ large at fixed $j$, then $j$ large gives $r$. Reversing the order gives zero. This last assertion is an immediate consequence of eventual equality in the two strict regions. There is no uniform cutoff on the arm. The moving modes have not been identified with the entering-edge probes of the exterior character.

These claims require neither density of $D$ in $H_p$ nor a self-adjoint extension. They leave open a complex Weyl representation, multiple independent modes, a dynamically selected Hamiltonian and a physical vacuum.
