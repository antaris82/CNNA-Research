# What turns a response into an event?

[Current PDF](CNNA_E1R4_EN.pdf) · [Current TeX](CNNA_E1R4_EN.tex) · [Register](../SERIES.tsv)

**Earlier reading text · Paper E.1R3**  
Edited by Jan Seeck · Review draft · 29 December 2026  
[PDF](CNNA_E1R3_EN.pdf) · [Typesetting source](CNNA_E1R3_EN.tex) · [Lean declarations](anchors.tsv) · [Series](../)

**Abstract.**
Two initially dark registers receive the entire energy of a calibrated preparation. On the preparation plane we compute both effects, including their common gain. A nonnegative quadratic response with a dark axis is rigid. Can the two weights then be read as the chances of the two possible records? Two lists of four actual sources agree on every quadratic form, yet one list always occupies one register and the other always occupies both. We give an attained distance to an exclusive record and test several proposed selection rules. We then compare the calculation with the detector response principle of Neumaier and Stör. A rate law would have to count specified events in a fixed instrument. Neither the energy calculation nor the uniqueness argument supplies those events.

**Place in the series.** At station 11 of [Paper A.2](../A.2/) we read two cuts of a real energy space after a specified evolution. [Paper E.2](../E.2/) adds an apparatus, a counting rule and an experimental comparison.

## 1  A source and two registers

Release a pulse and wait. Suppose the left register contains nine units and the right sixteen. This could be the complete account of a single pulse. The same ratio could describe the destinations of twenty-five separate, equal pulses. Even an exact energy balance leaves a question about what was counted. We shall keep the single preparation in view throughout.

### 1.1  Which quantities are read?

Fix a reference vertex $p$ on the rootless tree $\Omega$ and set the potential there to zero. Use the real Haar energy completion $H(p)$, with symmetric pairing $B$ and $E(x)=B(x,x)$. The scalars are the constructed reals of Paper A.1. A name in the completion specifies approximants and an error modulus. We use the word energy for this quadratic form. Identifying it with a measured flux or a Hamiltonian would be an additional step.

Choose a lateral site $g$ with two selected child directions. Its branching index is zero. Choose a partner index $f$ at least as large as this index in the path order of Paper A.1. The indices count steps. A duration in seconds has yet to be assigned. Write $c$ for the self amplitude at $(g,f)$, $P_L,P_R$ for the two reminimization projections at the register cuts, and $W_m$ for $m$ protected rounds. The two orthogonal record subspaces, called lanes, use the Boolean labels false for left and true for right. One round writes and then advances twice. Its action is the same at every iteration.

> **Lean** · [Two cuts](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L49-L50) · [One round](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L375-L376) · [Iteration](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L841-L842) · [Energy](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L847-L856)

A register packet $u_i(j)$ adds the two unit modes of lane $i$ at ages $j,j+1$. Its energy is two. Different lanes are orthogonal, as are packets of a single lane whose starting ages differ by two. The latter qualification matters because neighbouring packets share a mode. Put

$$
 S_j(v,w)=v u_L(j)+w u_R(j).
$$

The writer sends a fresh pair of storage coordinates $(v+w,v-w)$ to $S_0(v,w)$. One advance increases both ages by one. The writer leaves the older packets used below intact. Thus the same two fixed cuts can be read after the packets have moved.

> **Lean** · [Packet](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L52-L53) · [Stored pair](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L320-L321) · [Writing](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L262-L277) · [Age shift](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L307-L318) · [Older packets](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L365-L373) · [Cut reads](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L330-L347)

### 1.2  Preparing the pulse

The input $X(a,b)$ initially has no register component. It has a leading zero at the source, an input port value $c^2(a+b)$ and a finite tail. To specify that tail, let $A(e,t)$ and $T(e,t)$ denote the input and incoming memory from the inverse port for emission $e$ and outgoing memory $t$. With

$$
 e_1=c^3(a-b),\qquad e_2=-c(a+b),\qquad e_3=-c(a-b),
$$

put $t_4=0$, $t_3=T(e_3,t_4)$ and $t_2=T(e_2,t_3)$. The tail is

$$
 [A(e_1,t_2),\, A(e_2,t_3),\, A(e_3,t_4),\,0].
$$

The chosen input prepares two successive sum and difference pairs. The recurrence must still supply the first emission and clear the final memory.

> **Lean** · [Input port](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L26-L28) · [Inverse preparation](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L30-L37) · [Source](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L39-L40) · [Initial darkness](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L198-L234) · [Entry](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L54-L63)

**Theorem 1.1 (Complete register balance).** 
For every real $a,b$ and every native step index $n$, put $x_n=W_{4+n}X(a,b)$ and $E_i=E(P_i x_n)$. Then

$$
\tag{1.1}
 G=2c^2+2c^6,\qquad E_L=Ga^2,\qquad E_R=Gb^2,\qquad E_L+E_R=E(X(a,b)).
$$

The same two functions of $a,b$ apply at every one of these horizons.

**Proof.** 
After entry, the recurrence gives $c^3(a+b),e_1,e_2,e_3$ in that order and terminal memory zero. In the chronological sign convention the stored vector at the observation horizon is

$$
\tag{1.2}
 x_n=S_j(-ca,cb)+S_{j+2}(c^3a,-c^3b),
$$

where $j$ is the burst age for $n$. The earlier pair occupies the older packet. Apply the two cuts. The left energies are $2c^2a^2$ and $2c^6a^2$. The right has the same two terms with $b$ in place of $a$. The four terms exhaust the stored vector and the rounds preserve energy. This proves the last equality as well as both coefficients.

> **Lean** · [Four emissions](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L65-L107) · [Stored vector](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L130-L173) · [Register energies](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L180-L196) · [Complete sum](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L253-L283) · [Source energy](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L49-L58)

**Division.** 
When $G>0$ and $a^2+b^2>0$, divide by $E(X)$ to obtain

$$
 w_L=\frac{a^2}{a^2+b^2},\qquad w_R=\frac{b^2}{a^2+b^2}.
$$

For $a^2+b^2=1$ the fractions are $a^2,b^2$. This is arithmetic on the stated domain. The anchors certify the undivided identities. A source of energy zero has no such fractions. In particular we use positive denominators explicitly, since mere negated equality need not supply constructive apartness.

> **Additional source check for Section 1.1** · [Register packet](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L52-L53) · [Packet norm](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L182-L187) · [Distinct lanes](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0184/GenesisDRPProtectedBridge.lean#L204-L213) · [Two ages at one cut](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0186/GenesisDRPProtectedBurst.lean#L162-L192) · [Complete sum](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L253-L283)

## 2  What persists?

The vector in (1.2) changes age. The measured energy stays fixed. To locate its dependence on the source, run the adjoint back through the same number of rounds. Write

$$
 D_i(n)=W_{4+n}^{*}P_i W_{4+n}.
$$

Here the adjoint is the explicit reversed composition. For any input $x$ the pairing identity gives $B(x,D_i(n)x)=E(P_i W_{4+n}x)$. This requires no surjectivity of the forward map.

> **Lean** · [Reverse rounds](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean#L57-L65) · [Effect](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean#L82-L83) · [Pairing](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean#L94-L98)

**Proposition 2.1 (The two effects on the preparation plane).** 
Write $u=X(1,0)$ and $v=X(0,1)$. Then $B(u,v)=0$, $E(u)=E(v)=G$ and $X(a,b)=au+bv$. For every $m,n$,

$$
 D_L(n)X(a,b)=X(a,0),\qquad D_R(m)X(a,b)=X(0,b).
$$

The sum recovers the source even with different delays.

**Proof.** 
The source recurrence is linear in its two coefficients. In the packet expression each cut retains precisely the evolution of the corresponding axis preparation. Reversal after the forward rounds is a left inverse. This gives both vector identities. Orthogonality follows from the separated packets and preservation of the pairing, and (1.1) supplies the lengths.

> **Lean** · [Source span](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L317-L333) · [Orthogonality](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean#L335-L358) · [Left inverse](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean#L67-L80) · [Recovered axes](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean#L118-L127) · [Unequal delays](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0193/GenesisDRPRecordPullback.lean#L150-L158)

For $G>0$ this gives two complementary projections on the preparation plane. On a larger input space a compression can be an effect without being a projection. No completeness assertion for arbitrary incoming states follows from this calculation. Nor do repeated readings of a single packet constitute repeated arrivals.

## 3  How much does calibration fix?

**Theorem 3.1 (A dark axis removes the mixed term).** 
Suppose $L,R$ are real homogeneous quadratic forms, each nonnegative for all real pairs. Suppose $(L,R)(1,0)=(\gamma,0)$ and $(L,R)(0,1)=(0,\gamma)$. Then

$$
 L(a,b)=\gamma a^2,\qquad R(a,b)=\gamma b^2,\qquad
 G L=\gamma E_L,\qquad G R=\gamma E_R .
$$

**Proof.** 
Write $L(s,t)=ks^2+\ell st+mt^2$. Calibration gives $m=0$ and $k=\gamma$. At $(s,t)=(\ell,-(k+1))$ the form equals $-\ell^2$. Positivity forces $\ell=0$. Exchange the axes for $R$ and multiply by the gain in (1.1).

> **Lean** · [Negative test](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean#L51-L60) · [Uniqueness](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean#L80-L95) · [Undivided comparison](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean#L139-L157) · [Weighted lists](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean#L173-L186)

Exact darkness does work here. If $k>0$ and the dark value is replaced by leakage $m$, testing at $(-\ell,2k)$ gives $\ell^2\le4km$. For instance $(s+\delta t)^2$ saturates the bound with $m=\delta^2$. A small leakage can allow a mixed coefficient of order $\sqrt m$.

> **Lean** · [Leakage bound](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateRigidity.lean#L109-L116)

A candidate rate could obey the hypotheses. A clock, an event predicate and a reason for the quadratic law are still needed. If one adds source vectors, the left energy of $X(1,0)+X(1,0)$ is $4G$. Combining two equal entries in an energy account gives $2G$. The additivity relevant to a detector acts on a different variable. We identify it in Section 8.

## 4  Can both registers be occupied?

Call a register occupied if its recorded energy is nonzero. This is a predicate on the stored state. There is no threshold, timestamp or reset in this definition. Exactly one means that one predicate holds and the other fails.

**Proposition 4.1 (Persistent double occupancy).** 
If $G\ne0$, $a\ne0$ and $b\ne0$, both registers are occupied for every $n$ in Theorem 1.1. Neither energy equals the total.

**Proof.** 
Both products in (1.1) are nonzero. If either were the total, cancellation in the complete sum would make the other zero.

> **Lean** · [Both occupied](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L66-L90) · [Additive obstruction](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L21-L38)

More generally, let an additive evolution send $u$ to a vector visible only at the left cut and $v$ to one visible only at the right cut, with both designated projections nonzero. Linearity of each cut applied to the evolved sum preserves both of these projections. The argument concerns the unconditioned sum. An additional operation selecting an outcome would change the question.

**The binary and ternary example.** 
Use the binary site with partner $f=1$. Here the gain has a strict positive witness. In the width comparison of [Paper A.2](../A.2/), the pair $2,3$ at length one has squared principal cosine $1/8$ and reflection-product cosine $-3/4$. The port convention of [Paper E.2](../E.2/) uses the latter rotation. The following comparison uses the actual register gain obtained in (1.1). The numbers $3/5$ and $4/5$ specify a preparation we choose so that its energy is easy to compare with that of an axis.

$$
\begin{array}{c|c|cc}
 (a,b)& E(X) & E_L & E_R\\ \hline
 (1,0) & G&G&0\\
 (3/5,4/5)&G&9G/25&16G/25
\end{array}
$$

The two rows have equal energy. They give different answers to the question in this section even after an arbitrarily long further wait.

> **Lean** · [Evaluated gain](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L155-L170) · [Strict positivity](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L71-L81) · [Equal energy witness](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L217-L244)

## 5  What can an average identify?

**Theorem 5.1 (Four preparations).** 
At the preceding site and partner, put $a=3/5$ and $b=4/5$. Give the four positions of each of the following lists equal weight, retaining repetitions:

$$
\begin{aligned}
 \mathcal A&=((1,0),(1,0),(0,1),(0,1)),\\
 \mathcal C&=((a,b),(a,-b),(b,a),(b,-a)).
\end{aligned}
$$

Apply the same map $X$ and the same rounds to every entry. Every homogeneous quadratic form on the coefficient pair has the same mean on both lists. Each member of $\mathcal A$ occupies exactly one register. Each member of $\mathcal C$ occupies both.

**Proof.** 
The sum of $ks^2+\ell st+mt^2$ is $2(k+m)$ on the first list. On the second the two sign pairs cancel the mixed terms, and each square has sum $2(a^2+b^2)=2$. In particular both register means equal $G/2$. Apply (1.1) to the individual entries to obtain the occupancy statements. For any two test vectors $z,w\in H(p)$ the product

$$
  B(z,X(s,t))\,B(w,X(s,t))
$$

is also a quadratic form by Proposition 2.1. This includes any pair of test vectors for the source, even if neither vector lies in the source plane.

> **Lean** · [Axis list](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L17-L17) · [Signed list](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L19-L20) · [Quadratic sums](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L54-L57) · [Record sums](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L98-L118)

> **Lean** · [Single occupancy](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L126-L148) · [Double occupancy](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L150-L165) · [Products of test readings](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPRateIdentifiability.lean#L173-L193)

**A statistic that separates them.** 
Keep the two energies of each entry together before averaging. Then

$$
 \overline{E_LE_R}_{\mathcal A}=0,\qquad
 \overline{E_LE_R}_{\mathcal C}=\frac{144}{625}G^2.
$$

The first calculation uses a zero factor in each row. The second uses $9\cdot16$ in each row. The statistic is fourth order in source coefficients. Multiplying the marginal means instead gives $G^2/4$ on both lists. The distinction will recur when we discuss coincidences.

No random mechanism has been used. In the usual two-dimensional quantum comparison, each list represents the same normalized density matrix $I/2$. Decompositions of a given density matrix are in general nonunique (HJW). A fixed single-copy positive operator-valued measure (POVM) on that matrix has identical statistics on the two lists. Our fourth-order calculation needs access to the memberwise values. It cannot be interpreted as a linear measurement distinguishing equal density operators.

## 6  Distance to an exclusive record

Suppose the entire pulse must still be accounted for and the final vector must lie in one register. A useful comparison class is the shell

$$
 \mathcal S_i(x)=\{y\in H(p):P_i y=y,\ E(y)=E(x)\}.
$$

Demanding only that the other cut be dark would allow energy elsewhere. We impose the stronger condition explicitly.

**Theorem 6.1 (Attained cost on the shell).** 
Take $a,b>0$ with $a^2+b^2=1$ and let $x=x_n$. Then

$$
 \min_{y\in\mathcal S_L(x)} E(x-y)=2G(1-a),\qquad
 \min_{y\in\mathcal S_R(x)} E(x-y)=2G(1-b).
$$

**Proof.** 
For either cut $P$, put $t=a$ or $b$ respectively. Then $E(Px)=t^2 E(x)$. For $Py=y$ and $E(y)=E(x)$, expand both sides, using $B(Px,y)=B(x,y)$:

$$
 t\bigl(E(x-y)-2(1-t)E(x)\bigr)=E(Px-ty).
$$

The right side is nonnegative and $t>0$. For the left cut take $y=W_{4+n}X(1,0)$ and for the right take $y=W_{4+n}X(0,1)$. The stored vector formula gives $Px=ty$ and $Py=y$. Each axis has energy $G$. Both lower bounds are attained.

> **Lean** · [Exact remainder](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0196/GenesisDRPExclusiveDistance.lean#L31-L45) · [Lower bound](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0196/GenesisDRPExclusiveDistance.lean#L47-L58) · [Equality](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0196/GenesisDRPExclusiveDistance.lean#L60-L79) · [Both shells](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0196/GenesisDRPExclusiveDistance.lean#L107-L152)

In ordinary real notation the nearer shell costs $2G(1-\max(a,b))$ in squared norm. For the second row in Section 4, the costs are $4G/5$ and $2G/5$. With $G>0$ the lower value is still positive. Waiting through more protected rounds does not reduce it. If energy can be discarded, $P_R x$ itself costs only $9G/25$ in squared displacement and has energy $16G/25$. This illustrates the role of the shell. These numbers measure neither heat dissipation nor elapsed time.

## 7  Rules for choosing a side

### 7.1  Which information may the rule use?

**Exchange.** 
On $X(a,a)$ the recorded energies are equal. A deterministic selector based only on the pair of energies and required to exchange its answer when the lanes are swapped would have to equal its opposite. On Boolean occupancies, a swap-equivariant map sends $(1,1)$ to a swap-fixed pair. Neither exclusive answer is fixed.

**Monotonicity.** 
Take the binary site and partner one. Encode the two amplitudes independently by zero and one. A rule on energies must retain the left bit at $(G,0)$ and the right bit at $(0,G)$. If increasing either input can never remove an output bit, both bits survive at $(G,G)$. Independent rules retaining their own positive inputs fail for the same reason. Left priority, $(u,v)\mapsto(u,v\wedge\neg u)$, selects exactly one on every occupied Boolean pair. It breaks exchange symmetry and can remove a right mark when the left arrives. Thus the restrictions on the rule are essential.

> **Lean** · [Equal weights](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L102-L110) · [Swap](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPXorBoundary.lean#L144-L150) · [Separate maps](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPXorBoundary.lean#L134-L142) · [Ordered energies](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPXorBoundary.lean#L171-L187)

> **Lean** · [Priority soundness](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPXorBoundary.lean#L50-L52) · [Priority on occupied pairs](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPXorBoundary.lean#L54-L56)

**A quadratic recoding.** 
Suppose a proposed left output $F$ has $F(1,0)=K\ne0$, $F(0,2)=0$ and satisfies the parallelogram identity at these inputs. Then

$$
 F(1,2)+F(1,-2)=2K.
$$

If each mixed input assigned either zero or its entire energy $5K$ to the left, the sum would be $0$, $5K$ or $10K$. None works. The register realization takes $K=G$ at partner one. This argument uses only the displayed test of the parallelogram identity. A threshold counter with memory has no obligation to satisfy it.

> **Lean** · [Parallelogram test](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L140-L147) · [Calibrated source](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0189/GenesisDRPExclusiveRecord.lean#L246-L270)

### 7.2  Can the input be classified exactly?

For the same partner read the left register of $X(t,1)$ at a fixed horizon. Its value $e(t)=Gt^2$ vanishes precisely at zero. Strict positivity is equivalent to apartness from zero. On the full native scalar domain the following are equivalences of propositions:

$$
\begin{aligned}
 (\forall t,\ e(t)=0\ \lor\ e(t)\ne0)&\iff\mathrm{WLPO},\\
 (\forall t,\ e(t)\ne0\ \Longrightarrow\ e(t)>0)&\iff\text{Markov's principle},\\
 (\forall t,\ e(t)=0\ \lor\ e(t)>0)&\iff\mathrm{LPO}.
\end{aligned}
$$

The weak and full limited principles of omniscience distinguish denying an all-zero stream from exhibiting a hit. For any fixed finite prefix a delayed hit can agree with the zero name until after that prefix. No classifier constant on that zero prefix can correctly separate darkness from strict positivity for the entire delayed family. A finite threshold with a supplied separation margin poses a different problem. See [Paper B.1](../B.1/) for the general logic.

> **Lean** · [Particular read](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L62-L65) · [Zero](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L83-L86) · [Apartness](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L88-L92) · [WLPO](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L94-L105) · [Markov](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L107-L118) · [LPO](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L120-L131)

> **Lean** · [Delayed hit](https://github.com/antaris82/CNNA-Research/blob/7ccf5859b9118ec7fc5062f8edfaf0f2dbb3069b/PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean#L202-L219)

## 8  From energy to a detector rate

We now use standard real matrices and, where specified, complex Hilbert spaces, positive operators and probability. The arguments from this point are comparisons and paper proofs. They add no declarations to the native carrier.

### 8.1  The variable in which the response is additive

Put $z=(a,b)^{\mathsf T}$ and $M=Gzz^{\mathsf T}$. For a finite list with weights $\lambda_j\ge0$, add the individual matrices with those weights. If $F_L,F_R$ project onto the two coordinate axes, then

$$
 M=G\sum_j\lambda_j z_j z_j^{\mathsf T},\qquad
 \sum_j\lambda_j E_i(z_j)=\operatorname{tr}(M F_i),\qquad
 \sum_i\operatorname{tr}(M F_i)=\operatorname{tr}M .
$$

This follows by multiplying out the diagonal entries. For fixed $G>0$ the spectral decomposition realizes every real positive semidefinite two-by-two matrix in this form. This construction records weighted second moments. Combining two preparations in the list adds their matrices. Preparing their vector sum would introduce cross terms. No responses per second occur in this identity.

Four quantities can now be distinguished. The energy weight $w_i$ is dimensionless. A mean rate $r_i$ could be defined by the long-time mean of an event count per duration, for example $\lim_{T\to\infty}\mathbb E[N_i(T)]/T$ in a specified model. An observed relative frequency is a ratio such as $N_i(T)/\sum_j N_j(T)$ with positive denominator. A probability assigns mass to a specified event under a law, possibly conditional on a herald. Even a limit of the means does not alone give a limit on each history.

### 8.2  Neumaier and Stör's detector

Neumaier and Stör (NS, Secs. 2–3) work from one state of the universe in the Heisenberg description. A local system is specified by observables in a space-time region. The stationary source used in a laboratory description has its own normalization. Their Stern–Gerlach discussion separates the continuous macroscopic deposit from the question of an individual track. The local-equilibrium and coarse-graining arguments motivate the detector problem. The rate theorem begins at a later step.

For a fixed detector with finitely many elements assume the operational conditions of (NS, Secs. 4.2–4.4). On the full cone of stationary positive trace-class sources $\rho_S$, the intensity is $\operatorname{tr}\rho_S$. Each element has a resolved yes-or-no response criterion and a nonnegative mean rate $r_i(\rho_S)$, positive on at least one source. The rates are additive and positively homogeneous on the cone. Their sum is the intensity. The idealization excludes dark counts and dead time. The distinction between a resolved event at low intensity and an integrated reading matters in applying the criterion.

**Theorem 8.1 (Detector response, after Neumaier and Stör).** 
Under these conditions there are unique effects $F_i$ on the complex source space with

$$
 r_i(\rho_S)=\operatorname{tr}(\rho_S F_i),\qquad F_i\ge0,\qquad \sum_i F_i=I .
$$

**Proof.** 
If $A-B=C-D$ for positive trace-class operators, additivity at $A+D=C+B$ gives the same difference of rates. Thus each rate extends by differences to a real-linear functional on self-adjoint trace-class operators. The positive and negative parts of $X$ and the bound $r_i(A)\le\operatorname{tr} A$ give $|r_i(X)|\le\|X\|_1$. Complex linear extension is bounded. Trace duality supplies a bounded operator. Test rank-one positive operators to obtain positivity and the identity sum. Polarization gives uniqueness.

For a source normalized to unit intensity and scale readings $x_i$, the mean reading is $\sum_i x_i r_i=\operatorname{tr}(\rho_S\sum_i x_i F_i)$. This is the expectation formulation of the Born rule used in (NS, Sec. 4.4). Here the unknowns were the effects of the detector. In the converse type of question treated by Busch (Busch), one specifies a consistent probability assignment on effects and represents it by a state. Neither direction constructs a device from a signal.

**Scope of the comparison.** 
Section 3 assumes a quadratic law on real amplitudes and exact axis calibration. Theorem 8.1 starts from rates on a cone of operators. The real matrix identity above realizes the same algebraic form for energy. To identify the two physically, one would have to exhibit counts with that rate under a common time and intensity calibration across preparations. A new gain chosen for each input would evade this test.

Testing a family of diagonal states alone is insufficient in general. The two POVMs $(I/2,I/2)$ and $((I+\sigma_x)/2,(I-\sigma_x)/2)$ agree on every diagonal matrix, where $\sigma_x$ exchanges the coordinates. They disagree on the positive eigenstate of $\sigma_x$ with eigenvalue one. This example has no perfectly dark axis. It therefore respects Theorem 3.1.

### 8.3  Which part of the measurement problem is left?

We use the distinctions of (NS, Secs. 4.2–4.5 and 5). For the same candidate instrument, ask the following questions.

**MB and MD.** 
The detector response principle gives the Born expectation once the detector qualifies. Discrete responses of localized elements already enter the detector specification. Their occurrence in a model of matter needs an account of its own. A resolved response has an element label. This places no general requirement of exactly one response in every externally chosen time bin. Our double occupancy excludes the particular identification of all nonzero register energies with exclusive alternatives of one pulse.

**MP and MI1.** 
A persistent local equilibrium supports the classical fields used to read the apparatus in the Laplacian account. MI1 asks for a mathematically specified instrument whose localized event can be recognized by a sharp increase of an appropriate classical field integral with that persistence. The equality $E(P_i x_n)=E(P_i x_{n+1})$ concerns packets at different ages. It proves neither local equilibrium nor the onset of a macroscopic signal. A charged reservoir and an explicit write operation in [Paper E.2](../E.2/) give separate tests of the energy supply and storage requirements.

**MI2 and MC.** 
For that very instrument MI2 asks for a reduced stochastic process with the required mean rates. One needs a reduction, its error regime and its time scale. MC asks how effective state changes, including changes conditional on results, arise. The universal state in the proposed interpretation has no collapse. An effective operation on a subsystem is a further mathematical object. Our reversed rounds are adjoints of the storage map. They furnish no conditional law.

## 9  An event and its neighbours

### 9.1  How far can two means go?

Even if a device supplied binary flags $A,B$ in a given window, knowledge of $p=\Pr(A=1)$ and $q=\Pr(B=1)$ would leave one parameter free. Write $d=\Pr(A=B=1)$. The entire table is

$$
\begin{array}{c|cc}
 &B=0&B=1\\ \hline
 A=0&1-p-q+d&q-d\\
 A=1&p-d&d
\end{array}
\qquad
 \max(0,p+q-1)\le d\le\min(p,q).
$$

Nonnegativity gives both bounds and every value in the interval gives a law. For $p+q=1$, the probability of silence equals that of a double mark and the exclusive fraction is $1-2d$. At $p=9/25,\ q=16/25$ the exclusive fraction can range from $7/25$ to one. The additional condition of no silent windows would force exclusivity. This is a new condition on flags. Section 5 used energies and had no binary event law.

Even $d=0$ and $p=q=1/2$ do not settle order. Give a periodic word a uniformly random starting phase. Both $LRLR$ and $LLRR$ define stationary exclusive streams with those marginals. Their probabilities of repeating a label on the next step are zero and one half. This is a reason to keep the ordered labels in [Paper F.1](../F.1/).

### 9.2  Compressing a joint test

Let $Q_A,Q_B$ be commuting output effects, take their product as the specified joint test on that output, and let $V$ be an isometry. Put $F_i=V^*Q_iV$. Inserting $I=VV^*+(I-VV^*)$ gives

$$
 V^*Q_AQ_BV-F_AF_B=V^*Q_A(I-VV^*)Q_BV.
$$

Use $V\psi=(\psi,\psi)/\sqrt2$ and the projections onto the two summands. The specified joint effect is zero and stays zero under compression. The two compressed marginals are $I/2$ and their product is $I/4$. They commute. A joint test must therefore be reduced as a joint test. For general unsharp marginals the choice of joint test itself requires specification.

For a herald $h$ and two flags $a,b$, let completely positive operations $\mathcal I_{hab}$ sum to a trace-preserving map. When the denominator is positive, the conditional double response is

$$
 \Pr(11\mid h=1)=
 \frac{\operatorname{tr}\mathcal I_{111}(\rho)}
 {\sum_{a,b}\operatorname{tr}\mathcal I_{1ab}(\rho)} .
$$

The labels specify which trials enter the denominator. A singles normalization or a sum of register energies would generally give a different statistic.

### 9.3  The next measurement

An instrument specifies output states as well as result probabilities (DL). Let $P_0,P_1$ be orthogonal rank-one projections summing to the identity of a two-dimensional space. Compare

$$
 \mathcal L_i(\rho)=P_i\rho P_i,\qquad
 \mathcal J_i(\rho)=\operatorname{tr}(P_i\rho)P_0 .
$$

These are the projective Lüders operation (Luders) and a read followed by preparation of state zero. The latter has Kraus operator $|0\rangle\langle i|$. The traces agree for every input. Condition on result one with positive probability and repeat the same test. The next result is one with certainty under the first operation and zero with certainty under the second. Even a fully specified single-time POVM leaves this part of MC open.

## 10  Where is the individual result?

Take the same incoming pair, the same cuts and the same two positive entries. What further description would entitle an observer to report a single left result? The following comparisons concern that question alone. No equivalence of the underlying theories is assumed.

**An experimental report.** 
In Bohr's account (Bohr) the arrangement and what was recorded must be communicable in classical terms. Here the preparation and the two energy readings can be reported. To report a click instead one must say how the apparatus identifies it. The specification of the cuts by itself falls short of that description.

**Relative records.** 
In Everett's relative-state formulation (Everett), correlations with distinct observer memories are part of the dynamical description. A report is read relative to such a memory. Two occupied coordinates in a direct sum supply no such observer correlation. A theorem excluding a symmetric choice of one global bit does not exclude relative records. In Rovelli's relational account (Rovelli) one would have to name the interacting systems and the event relative to them. Choosing coordinates at a reference vertex does not specify that interaction.

**An actual configuration.** 
In the Bohmian analysis of measurement (DGZ), the apparatus has an actual configuration. A pointer result can be read from its region of configuration space. Quantum equilibrium enters the statistical account. Neither a configuration trajectory nor an equilibrium distribution over such configurations occurs in our pair of register energies. A selector with that additional input lies outside Section 7.

**Modified dynamics.** 
The spontaneous localization model of Ghirardi, Rimini and Weber (GRW) changes the dynamics by a stochastic localization law. The protected evolution here preserves the energy of the two occupied packets. The shell distance in Section 6 compares possible vectors under an energy constraint. It supplies neither a localization law nor a bound for a model that changes that constraint.

**Decoherence.** 
Environmental monitoring can suppress interference in a preferred description (Zurek). For example a pair of amplitudes correlated with orthogonal environment states gives a reduced diagonal matrix with both original weights. This explains the disappearance of a cross term in that reduction. Specifying an individual conditioned output requires more than this diagonal matrix. The example uses a tensor product on the comparison side. The two registers of Section 1 were defined by cuts of one real space.

## 11  What would complete the test?

Return to the nine and sixteen units. To test a rate claim, keep the same prepared device, specify the localized signal, the clock, recovery and the windows, and vary intensity while holding the response criterion fixed. Count silent windows and doubles as well as single marks. Then retain the next label after each herald. The three tests examine different assumptions even when the ratio of the two means agrees exactly.

[Paper E.2](../E.2/), Section 7, applies the intensity test to a particular receiver. It also examines preparations with identical local credit distributions and different coincidences. A counter can enforce an integer identity for a train of doses. Deriving its physical event and deriving a stochastic law for the same instrument remain open. The complete result here is the response calculation and the precise failure of its proposed implication to an exclusive record.

**Verification.** 
The small links identify declarations in the native sources, pinned independently of the paper references. The accompanying declaration table gives the file, source range and blob for each link. Explanatory ratios, the fourth-order statistic, the probability examples and the operator comparisons are paper arguments. A link records a source location. The status of independent kernel checks is reported separately in [Paper Z.1](../Z.1/) and the series register. ChatGPT (OpenAI) prepared the manuscript and checked it against the code.

## References

**NS** A. Neumaier and T. Stör. *Measurement in a Laplacian Quantum Universe*. [Entropy **28** (2026), 1265](https://doi.org/10.3390/e28111265). Sections 2–5, especially Sections 4.2–4.5, Theorem 1 and equations (9)–(10).

**Busch** P. Busch. *Quantum states and generalized observables. A simple proof of Gleason's theorem*. [Physical Review Letters **91** (2003), 120403](https://arxiv.org/abs/quant-ph/9909073).

**HJW** L. P. Hughston, R. Jozsa and W. K. Wootters. *A complete classification of quantum ensembles having a given density matrix*. [Physics Letters A **183** (1993), 14–18](https://doi.org/10.1016/0375-9601%2893%2990880-9).

**DL** E. B. Davies and J. T. Lewis. *An operational approach to quantum probability*. [Communications in Mathematical Physics **17** (1970), 239–260](https://doi.org/10.1007/BF01647093).

**Luders** G. Lüders. *Über die Zustandsänderung durch den Meßprozess*. Annalen der Physik (1951). [Translation and discussion by K. A. Kirkpatrick](https://arxiv.org/abs/quant-ph/0403007).

**Bohr** N. Bohr. *Discussion with Einstein on epistemological problems in atomic physics*. In P. A. Schilpp (ed.), *Albert Einstein, Philosopher-Scientist* (1949), 199–241.

**Everett** H. Everett III. *Relative State Formulation of Quantum Mechanics*. [Reviews of Modern Physics **29** (1957), 454–462](https://doi.org/10.1103/RevModPhys.29.454).

**Rovelli** C. Rovelli. *The relational interpretation of quantum physics*. [arXiv 2109.09170](https://arxiv.org/abs/2109.09170).

**DGZ** D. Dürr, S. Goldstein and N. Zanghì. *Quantum equilibrium and the role of operators as observables in quantum theory*. [quant-ph/0308038](https://arxiv.org/abs/quant-ph/0308038).

**GRW** G. C. Ghirardi, A. Rimini and T. Weber. *Unified dynamics for microscopic and macroscopic systems*. [Physical Review D **34** (1986), 470–491](https://doi.org/10.1103/PhysRevD.34.470).

**Zurek** W. H. Zurek. *Decoherence, einselection, and the quantum origins of the classical*. [Reviews of Modern Physics **75** (2003), 715–775](https://arxiv.org/abs/quant-ph/0105127).
