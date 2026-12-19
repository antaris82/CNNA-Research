# A two-element symmetry on the real arm

[GParityDraft.lean](GParityDraft.lean) imports only `GGeneratorDraft`. Write $S$ for the unit forward shift, $U_u$ for a forward shift with real weights $u_j$, $N$ for `clock` and $X_0$ for the lowest outgoing mode. All identities hold on the algebraic arm and its real algebra `Op` of adjoint pairs.

## Construction and action

Set $d_0=1$, $d_{j+1}=-d_j$ and $V=S^*U_d$. The two shifts give $V X_j=d_j X_j$. Hence $V$ fixes $X_0$, is self-adjoint for the arm pairing and satisfies $V^2=I$. Conjugation $\alpha(a)=VaV$ preserves the unit, sums, real scalar multiplication, products and star. The law `twoStep_compose` realizes the group of order two by Boolean exclusive-or. The action is faithful because $\alpha(S)=-S\ne S$.

For every weight sequence both ladder directions change sign. On matrix units $E_{ij}$ the factor is $(-1)^{i+j}$. The vacuum functional is invariant, $\alpha(N)=N$ and $\alpha([N,a])=[N,\alpha(a)]$. The Lean names `flipTime` and `twoStep` denote a parity action. No physical time interval or time reversal is identified here.

## Exact boundary of the real scalar ansatz

Suppose $a$ preserves the quadratic form, fixes $X_0$ as a vector and satisfies $aS=cSa$ for one real scalar $c$. Acting on $X_0$ and testing at $X_1$ forces $c^2=1$. Constructive apartness and uniqueness of the nonnegative square root give the two signs. The value on $X_0$ and the scalar relation determine the action on all modes, hence on the arm. Thus `crossing_real_classification` gives exactly

$$
(c=1\ \land\ a=I)\quad\lor\quad(c=-1\ \land\ a=V).
$$

If every time label $t$ admits a label $h$ with $a(t)=a(h)^2$, each $a(t)$ is the identity by `crossing_divisible_trivial`. This includes additive real-time representations under the stated assumptions, without continuity. Other actions, including those mixing real components or using complex phases, fall outside the classification. Choosing this scalar covariance condition remains a modeling decision.

## Check

Lean 4.35.0 checked this draft against the supplied native compiled dependencies. With those directories on `LEAN_PATH`, run `lean -j1 -o GParityDraft.olean GParityDraft.lean`. The isolated check covered all 4 definitions and 35 theorems. See the [joint replay](../joint/README.md). Only `propext` and `Quot.sound` occur. This is an unsealed draft.
