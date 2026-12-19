# Can a simultaneous compromise retain the original energy?

We test a symmetric rule on the **two squared turns** $F=W_0^2,\ G=W_1^2$ of the [actual four-space](../transport/JOINT.md). Their [three-turn counterparts](../frustration/COST.md) have a different mean, a projection at the joined resonance. Here the two demands are evaluated on a single unit input $x$. We minimize the mean of the two squared errors subject to retaining unit energy. This is an extra prescription. Neither the objective nor the restriction to these two outputs is forced by Ω.

## The variational step

For $a=Fx,b=Gx$, put $M=(F+G)/2$, $L(w)=(\|w-a\|^2+\|w-b\|^2)/2$. For any $Mx=r u$ with $\|w\|=\|u\|$,
$$
L(w)=L(u)+r\|w-u\|^2.
$$
Thus on the unit sphere the unique least-error response for $Mx\ne0$ is
$$
x'=Mx/\|Mx\|,\qquad
\|Mx\|^2+\|(F-G)x/2\|^2=1.
$$
If the mean vanishes, all unit outputs tie. [SphereMeanDraft.lean](SphereMeanDraft.lean) proves the gap, minimality, equality case, tie and budget for supplied scalings on the native completion. The positive normalization, spectral analysis and iteration below are real Hilbert space deductions. Normalizing preserves the individual norm. In general it changes pairings between preparations. It also removes a contrast from the state passed to the next step.

## A finite pair relaxes if the preparation has a common fixed part

Write $V=\operatorname{span}(H,K,c,t)$ and $e=\sqrt A H+b_0$ for the marked upper edge, with $A=\rho_q\rho_m$ and $\|b_0\|^2=1-A>0$. Both maps fix $b_0$. On $V$ the two angles of $F^{-1}G$ have the same gaps $s_\pm$ as in [JOINT](../transport/JOINT.md). Reversing one angle preserves the trace and determinant of identity minus the product there because the frame overlap has rank one. Thus $M^*M=(2I+F^{-1}G+G^{-1}F)/4$ has eigenvalues $1-s_\pm/2$ strictly between zero and one on $V$. In particular $M$ strictly contracts every moving direction there.

Positive factors cancel at the following normalization. Starting at $e$ the exact iterate and the fraction on its common fixed residual are
$$
x_n=\frac{b_0+\sqrt A M^n H}{\sqrt{1-A+A\|M^n H\|^2}},\qquad
R_n=\frac{1-A}{1-A+A\|M^n H\|^2}.
$$
Hence $R_n$ strictly increases to one and $x_n\to b_0/\|b_0\|$. If instead the initial unit lies entirely in $V$, normalization leaves it in $V$ at every step. No fixed component appears. Moreover the product of the one-step squared normalization factors from $e$ is $\|M^n e\|^2\ge1-A$. The sum of the squared contrasts over any number of steps is at most $-\log(1-A)$ by $1-z\le-\log z$. An isometry fixing $b_0$ would keep its pairing with $b_0$ constant. Thus a single such linear isometry on this carrier cannot implement the update.

## A transition at a growing number of steps

Use the [maximal balanced triples](../passages/BALANCE.md) $(q,2q-1,(2q-1)^2)$, beginning with $(2,3,9)$. Put $\rho=1-1/q$, $\alpha=4\arcsin(1/\sqrt{2q})$, $P=1-\cos\alpha=2(1-\rho^2)$ and $s=\sin\alpha$. The angles are equal. For $\delta=\pm1$ set $d=1+\delta\rho$. The two orthogonal planes with respective orthonormal bases
$$
u_\delta=(H-\delta t)/\sqrt2,\qquad v_\delta=(K+\delta c)/\sqrt{2d}
$$
reduce $M$. Applying the two rotations of angle $-\alpha$ gives the columns
$$
M_\delta=I+\tfrac12\begin{pmatrix}-P&s\sqrt d\\-s\sqrt d&-Pd\end{pmatrix},
\quad \det M_\delta=\rho^2,\quad
\cos\psi_\delta=\frac{\operatorname{tr}M_\delta}{2\rho}
=\rho-\delta(1-\rho^2)/2 .
$$
Both cosines are strictly between minus one and one. Put $J_\delta=(M_\delta/\rho-\cos\psi_\delta I)/\sin\psi_\delta$. Its square is $-I$ by the characteristic polynomial. Thus
$$
M_\delta^n=\rho^n\big(I\cos(n\psi_\delta)+J_\delta\sin(n\psi_\delta)\big).
$$
The fast angle is asymptotic to $2/\sqrt q$. The slow one is $2\arcsin(1/(2q))$. Direct substitution gives
$$
J_+\longrightarrow\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\qquad J_-\longrightarrow\begin{pmatrix}-1&\sqrt2\\-\sqrt2&1\end{pmatrix}.
$$
The bracketed factors and their inverses are uniformly bounded for all $q,n$ by the same formula with $n$ and $-n$. Since $H=(u_++u_-)/\sqrt2$, $\|M^n H\|^2$ lies between positive constants times $\rho^{2n}$. Now $1-A=(3q-2)/(q(2q-1))$. For every fixed $0<\eta<1/2$, the residual fraction therefore tends to zero at $\lfloor(1/2-\eta)q\log q\rfloor$ and to one at $\lfloor(1/2+\eta)q\log q\rfloor$. The first crossing of any fixed interior fraction takes $\tfrac12 q\log q+O(q)$ steps. This is a relative delay. The moving part keeps oscillating during the delay.

## Even the transition retains phase

Set $n=\lfloor q(\tfrac12\log q+h)\rfloor$ with $h$ fixed. The fast bracket has first-column squared norm $1+o(1)$. The slow one has $2-\cos(2n\psi_-)-\sin(2n\psi_-)+o(1)$. Since $q\rho^{2n}\to e^{-2h}$ and $2n\psi_-=\log q+2h+o(1)$,
$$
R_n=\frac{3}{3+e^{-2h}\big(3-\cos(\log q+2h)-\sin(\log q+2h)\big)}+o(1).
$$
There is **no single transition profile** along all integer widths. Nearest integers to $\exp(2\pi k+\phi)$ realize every limiting phase $\phi$ modulo $2\pi$. For example at $h=0$ the two phases zero and $\pi$ give $3/5$ and $3/7$. Keeping only the leading growth scale would conceal this dependence.

The residual direction itself varies with width. Its signed overlap with $e$ is only $\sqrt{1-A}$. Its increasing weight does not select one of two detectors. The result is a controlled model for delayed stabilization under an additional nonlinear rule. It neither gives a lifetime in physical units nor proves metastability for unitary Ω words. [Finite checks](sphere.py) compare the two plane formulas to the unreduced four-coordinate action.
