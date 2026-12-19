# Locating the intermediate signal at the third site

Take the [fixed 28-letter word](ECHO.md) in operator order $L=YZY^{-1}Z^{-1}$. This calculation concerns one specified implementation with **unreduced subword boundaries**. Cancellation of adjacent involutions preserves the endpoint but need not preserve an intermediate read. Write $\epsilon=q^{-1/2}$ and keep $a,b,s,\eta,\tau,\delta,J$ as there. Let $P$ be the orthogonal projection onto the entire outgoing edge row at $w$, the third site. The initial input is the first internal unit edge $e$.

## Actual intermediate change

The preparation after the rightmost subword satisfies
$$
 \frac{Z^{-1}e-e}{16\eta\tau}=s+O(\epsilon).
$$
Indeed $Z-I=16\eta\tau (K(a,s)+O(\epsilon))$, $\langle s,e\rangle=0$, $\langle a,e\rangle=\rho_q$ and $Z^{-1}=Z^*$. Hence
$$
 \frac{\|P(Z^{-1}e-e)\|}{16\eta\tau}=1+O(\epsilon).
$$
Here $s$ is a unit visible contrast at $w$, so $\|Ps\|^2=\rho_l$. The norm of its entire tail below that row is $1/\sqrt l$. The transfer starts with a small but distinguishable change concentrated on the third row. Reversing the isolated writing subword from $Z^{-1}$ to $Z$ changes its leading sign. Squaring the signal loses that sign. These are signed amplitudes without an assumption of detector access.

## The leading two-order difference factors through that row

Set $D=Y-I$, $E=Z-I$, $U=Y^{-1}Z^{-1}$. The exact identity is $L-I=(DE-ED)U$. For any orthogonal projection $P'$ onto a subset of the third row put
$$
 F(P')=(DP'E-EP'D)U.
$$
This is a linear decomposition of an operator difference. It introduces no actual intermediate measurement or extra operation in the word. Uniformly in the subset,
$$
 \left\|F(P')/\delta-\|P's\|^2 J\right\|_{\rm op}=O(\epsilon).
$$
In fact $D/(4\tau)=-K(b,s)+O(\epsilon)$ and $E/(16\eta\tau)=K(a,s)+O(\epsilon)$. Also $U=I+O(\epsilon)$. Since $a=e+O(\epsilon)$ and $b=f+O(\epsilon)$ in norm and $P'$ kills both internal edges, the only leading contraction between the two skew factors has coefficient $\langle s,P's\rangle$. The two terms give $f\otimes e$ and $-e\otimes f$ times that coefficient. This proves the estimate using $\delta=64\eta\tau^2$.

For $P'=P$ the remainder after removing the full third-row contribution therefore satisfies
$$
 \|(L-I)-F(P)\|_{\rm op}=O(\delta/\sqrt q).
$$
In this precise sense the leading generator is mediated by the third row. The total difference retains a signed effect on the two fixed inner edges even though its intermediate direction escapes every fixed finite row test.

## Which labels carry it?

The radial formula for $y=\tau s$ gives the squared coefficient of the individual edge leaving $w$ with label $i$ as
$$
 |\langle e_{w,i},s\rangle|^2 =
 \begin{cases}
 \rho_l(1/m-1/l) & i<m,\\
 \rho_l m/(l(l-m)) & m\le i<l,\\
 0 & i\ge l.
 \end{cases}
$$
The old labels together carry $\rho_l(1-m/l)$ and the fresh ones $\rho_l m/l$. At $l=2m$ they split the leading contribution equally. At $l=m+1$ almost all of it passes through a **single moving edge** at label $m$. Every fixed finite set of labels carries a vanishing share in either case. Since $s$ has bounded norm and its deeper tail vanishes, $s$ converges weakly to zero.

This is a transient intermediate signal inside a word with externally fixed order. The proof does not show that the signal selects the next action, is reliably readable at fixed precision, or persists as an independent control bit between completed words. A clocked relay, a controllable record and an autonomously selected history have different requirements.

[Exact controls](memory_echo.py) split the signed $e$-to-$f$ entry of the two-order difference using the first $q$ labels, the remaining old labels and the fresh labels. They use the full radial Gram table of [echo.py](echo.py), with rational contractions at finite widths.
