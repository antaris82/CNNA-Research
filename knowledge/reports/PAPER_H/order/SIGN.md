# Order, the first signed response and the sign of the clock

Source pin `2361ca5bdaed15169aca0bb09370219620d48826`. Paths beginning with `Phase3_` are relative to `PHASE_III/`. G numbers denote modules in `Interfaces/LocalGlobalBridge/Rootless_Global/`. The accompanying [SignRigidityDraft.lean](SignRigidityDraft.lean) proves the pair-space rigidity result below. The error estimate and the logarithm argument are analytical deductions.

## 1. Which order survives?

In `GlobalOmega/Primitive/Rootless_F0_A0/PrimitiveOmegaCore.lean` lines 823–846, a new side step prepends a label. Descent through $c::w$ first executes $w$, then $c$. The first executed operation is the oldest, at the right end. The same convention occurs for sector histories (G685 lines 18–23 and G688 lines 12–14). G716 lines 23–25 and 38–47 evaluate the tail first, then the second reflection of the head pair and finally its first reflection. A stored list and a left-to-right experimental schedule therefore need an explicit conversion.

The response recovers a pin-independent **partial** order of descent and the unique predecessor (`Phase3_0148/GenesisResponseOrder.lean` lines 77–115 and 157–181). A pair of incomparable siblings has no ancestry ordering. The filtration by admitted labels is extra information relative to that partial order. Even its thresholds at arities starting at two coincide for labels zero and one.

The endpoint can forget the sign. `Phase3_0174/GenesisDtNOrientation.lean` lines 340–353 compares two legal insertion histories of the same siblings. Their final DtN responses agree, their intermediate responses differ and their signed matrix elements are $+1,-1$. Lines 44–52, 79–82, 97–115 and 192–201 give reversal, the plane action, an overlap obstruction and equivariance under change of pin. An ordered edge pair determines an oriented plane. Requiring all consecutive overlapping pairs to define one operator would send the middle unit to two incompatible images. A direction defined on histories need not descend to endpoint data.

## 2. A single signed reading determines the whole paired operator

Fix a pin, base arity and nonempty word. The increments here are differences of successive **arity** projections along that word (`Phase3_0002/ArityChain.lean` lines 11–33). Write $u_i$ for their normalized pair-space representatives. An adjacent involutive matching on this one-sided sequence is unique (`Phase3_0013/AdjacentPairing.lean` lines 8–42). The actual birth rule holds an unmatched unit until the next arrival, then adds a directed normalized R181 expression (`Phase3_0021/BirthSchedule.lean` lines 9–30, 46–50 and 90–119). The sign is readable from the response. For older $i$ and newer $j$ the coupling is proportional with positive factor to $|u_j\rangle\langle u_i|-|u_i\rangle\langle u_j|$ (`Phase3_0014/DirectedCoupling.lean` lines 34–72 and `Phase3_0015/DirectedNormalization.lean` lines 38–55). The choice of directed subtraction is part of this rule. Cofinal optimality of the quadratic score alone allows a Boolean sign on each block (`Phase3_0024/SignCompleteness.lean` lines 15–44).

**New native result.** Let $T$ be the actual pair shift and $S$ a skew contraction for the positive pairing $B$. Suppose
$$
B(TX,S(TY))=B(X,SY)
$$
for all inputs. One further test suffices. Require $B(u_1,Su_0)$ to agree with the first completed birth response on the corresponding realized unit increments. Then $S=J$ on the entire pair space. The statement does not postulate $S^2=-I$, a band restriction, or a family of sign choices.

Indeed the first reading is exactly one. The native $T$ carries $u_{2n},u_{2n+1}$ to $u_{2n+2},u_{2n+3}$ by its coefficient and isometry laws (`Phase3_0058/PairShift.lean` lines 139–154 and 206–209). Stationarity propagates this reading to every pair. Saturation and skewness fix both columns, and `Phase3_0020/DirectedContraction.lean` lines 38–72 gives uniqueness. The draft proves this as `first_birth_rigidity`, with commutation as the sufficient special case `first_birth_commuting`. The chosen $J$ itself commutes with the shift (`Phase3_0059/ShiftDefect.lean` line 47). This concerns the paired subspace. Requiring stationarity is a substantive test on proposed extensions.

In a real Hilbert realization, if the first reading is at least $1-\delta$ and stationarity is exact, both columns of each pair differ from their $J$ columns by at most $\sqrt{2\delta}$ in norm. Expand the squared distance, use contraction and propagate the first reading. With per-step reading errors bounded by $\epsilon_k$, replace $\delta$ at block $n$ by $\delta+\sum_{k<n}\epsilon_k$. This controls each column, without asserting a uniform operator-norm estimate. Erasing the signed seed admits $-J$ as well. A one-increment shift $Uu_i=u_{i+1}$ already fails $UJ=JU$ on $u_0$ since $UJ u_0=u_2$ and $JUu_0=-u_0$. The pair shift and the one-increment shift are inequivalent tests.

## 3. Chronology and the spectral plane

For adjacent R249 projections $P,Q$ let $Pw=w$, $PQw=\lambda w$, $\|w\|=1$, $h=\sqrt{\lambda(1-\lambda)}>0$. There are two useful conventions,
$$
J_c=[P,Q]/h,\qquad J_f=-J_c,\qquad J_f w=(Qw-\lambda w)/h.
$$
The first is `ffFoilAdjacentJ` (G558 lines 10–13, G571 lines 10–12 and `Phase3_0199/GenesisFoilAdjacentTransport.lean` lines 20–51). The second points toward the new orthogonal component of $Qw$. `Phase3_0013/SpectralOrientation.lean` lines 16–38 and 51–66 intertwines the ordered pair $J$ with this **forward** sign via an explicit coordinate read. Use the positive path normalizer of `PHASE_II/RESEARCH_R252_GENERAL_COMPLEX_SUPPORT/R252_PathSupport.lean` lines 19–32. This map uses a chosen block and mode. It is not a global identification. The adjacent chart transport in Phase3_0199 lines 82–119 intertwines $J_c$, hence also $J_f$ by linearity. On these charts transport alone cannot decide between them.

**Sign consistency test.** If the base operation is to occur before the new operation, the chronological word acts as $R_QR_P$ with $R_A=2A-I$. On the active plane with $i=J_f$ this is multiplication by $2\lambda-1+2ih$, by applying it to $w$ and using orientation-preserving isometry. Its square is
$$
(R_Q R_P)^2=e^{-i\theta},\qquad \theta=4\arcsin\sqrt\lambda .
$$
G564 lines 10–17 defines `responseStep(P,Q)` in the opposite execution order and proves the inverse identity. Paper H's `CLOCKS.md` uses that opposite word **and** $i=J_c$, giving exactly the same numerical phase. Reversing only one of these choices conjugates the phase. The code defines both inverse words. One must still show that the chronological construction of the cuts governs their subsequent execution.

At arity $q\ge2$, $\lambda=(q-1)/q^3\le1/8$ by `Phase3_0200/FoilNativeFlow.lean` lines 32–46. Thus $0<\theta<\pi$. In chord units $d=4h$ the unique scalar frequency with $|\omega d|<\pi$ reproducing the doubled word in the convention $e^{-i\omega d}$ is $\omega=\theta/d>0$, tending to one. The other logarithms are $(\theta+2\pi k)/d$. Every family bounded as $q\to\infty$ must eventually take $k=0$. Even without boundedness, locally uniform convergence of the interpolating phases to a continuous group excludes infinitely many $k\ne0$, by evaluating at $t=\pi/|\omega|\to0$ along those indices. This determines a local low-frequency sign under the chronological rule. It supplies neither a dimensionful unit nor a common momentum action. The argument does not control branches in escaping high-frequency channels tested only by strong convergence.

Finally the sign measured by an ordered two-channel probe is a signed relation between two retained directions. The operation sending one unit to its partner is invertible there. It cannot alone justify discarding either outcome or selecting a unique event from a prepared superposition.
