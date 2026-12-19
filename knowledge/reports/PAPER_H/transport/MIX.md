# Long words can synthesize a rotation of two fixed Ω edges

**Status.** Analytical construction over the ordinary real Hilbert realization of the named energy carrier. The algebraic inputs below have native sources. The synthesis and limiting estimates are new deductions, not a Lean replay of this theorem. “Edge” always refers to an actual oriented Ω edge. No moving identification of carriers is used.

## Claim and cost of the construction

Let $e$ and $f$ be units of distinct edges leaving one node, or let $e$ enter the node from which $f$ leaves. For each angle $t$ there is a sequence of positive words of native turns on one comparison pin such that

$$
U_q(t)\ \xrightarrow{\rm strong}\ R_{e,f}(t),\qquad
R_{e,f}(t)e=\cos(t)e+\sin(t)f,\qquad
R_{e,f}(t)f=-\sin(t)e+\cos(t)f .
$$

The orthogonal complement is fixed in the limit. Every turn has arities $(p,p+1)$ with $p\ge q$. The construction uses three arity pairs, with $p=q,q^4,q^4+1$. The length is $O((1+|t|)q^5)$, an upper bound without an optimality claim. The words **revisit smaller views** after using larger ones. The statement concerns the admissibility condition of [WordBound](../reactivation/WORD.md), without monotone refinement inside a word. The starting edge, the branch to be addressed, the sequence and the angle are external choices.

## 1. Edge coefficients of a sector

Use actual arities rather than indices. Write $\rho_p=1-1/p$, and $w_{a,i}^{p}$ for the unit R249 evaluation contrast at $a$ pointing along $i<p$. Its boundary amplitudes are $A_i(i)=1$ and $A_i(j)=-1/(p-1)$ otherwise on the selected children. The drop at generation $n\ge1$ in the selected tree beginning with $j$ is
$$
-\rho_p\,p^{-(n-1)} A_i(j).
$$
All other drops vanish. This follows by differencing the profile $A_i(j)(1-p^{-n})$ in [G255](../../../../GlobalOmega/FreeResponse/Rootless_Global/G255NoteSectorProfiles.lean) with [R228 block lift](../../../../PHASE_II/RESEARCH_R228_P55_CLASSIFICATION/R228_SectorFiniteDensity.lean) and [R249 amplitudes and pairing](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean). In particular $w_{a,i}^{p}$ is close to **minus** the corresponding edge unit $e_{a,i}$, with squared difference $2/p$.

For an edge unit $g$ in the selected tree at depth $h+1$ from $a$, let $x_0=a,\ldots,x_h$ be the path to its source and $j_k$ the next label, including the final edge at $k=h$. Then
$$
P_{a,p}g=-\rho_p\sum_{k=0}^h p^{-(h-k)}w_{x_k,j_k}^{p}.
$$
Outside the selected tree the projection vanishes. Indeed a balanced block of amplitudes $B$ at $x_k$ pairs with the indicated contrast as $B(j_k)$ by `r249_eval_pair`. Other centers contribute zero by block orthogonality. Thus the proposed projection and $g$ have equal pairings with every balanced block. The claim follows from [`r249_zero_of_block_orth`](../../../../PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockDensity.lean). For a root edge this also agrees with [G699, `r183RootProjectorEntry`](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G699HaarFiniteResponseCommutant.lean).

A useful quantitative fact is that the sum of absolute coefficients of $w$ in each generation equals $2\rho_p$, and the energy beyond generation $L$ is $p^{-L}$. Both follow by summing the displayed drops. Truncating every contrast at four generations therefore approximates $P_{a,p}g$ with norm error at most $2p^{-2}$, by summing the absolute prefactors in the projection formula. The retained finite combination has sum of absolute coefficients at most $16$. These bounds apply also to the sum of admitted child projections on $g$, since only one child cone can contribute.

## 2. Selecting one edge by its child

Fix $a,c$ and let $K>c$. Write $W=W_a(K,K+1)$ and $C=W_{a\cdot c}(K+1,K+2)$. In the convention $W=(2D-I)(2E-I)$, $D=P_{a,K}$ and $E$ sums the $K$ selected child projections of arity $K+1$. Put $\mu=1/K^2$, $w_i=w_{a,i}^K$ and
$$
h_i=\frac{\mu w_i-Ew_i}{\sqrt{\mu(1-\mu)}}.
$$
By [StarCompression](../local_global/STAR.md), $Dw_i=w_i$, $DEw_i=\mu w_i$, so $w_i,h_i$ are orthonormal. On this ordered plane the turn is the rotation of angle $\pi-\epsilon_K$ with $\epsilon_K=2\arcsin(1/K)$. The first column is $(2\mu-1,2\sqrt{\mu(1-\mu)})$ and the second is $(-2\sqrt{\mu(1-\mu)},2\mu-1)$.

The partner can be located explicitly. Write $f_i=e_{a\cdot i,K}$, the first fresh edge, and $w'_K=w_{a\cdot i,K}^{K+1}$. On level $n\ge1$ below $a\cdot i$, the $K^n$ common edges have drops $-\rho_K/K^n$ and $+\rho_{K+1}/(K(K+1)^{n-1})$. Summing gives $\langle w_i,w'_K\rangle=-\rho_K/K$. Hence
$$
\langle w_i,f_i\rangle=0,\quad Ef_i=-\rho_{K+1} w'_K,\quad
\langle h_i,f_i\rangle=-\frac{\rho_K K^2}{(K+1)\sqrt{K^2-1}} .
$$
Thus $\|h_i+f_i\|=O(K^{-1/2})$, uniformly in $i<K$.

Choose $r$ the nearest even integer to $\pi/(2\epsilon_K)$, with a fixed tie convention. Since $|r\epsilon_K-\pi/2|\le\epsilon_K$, the two rotations give
$$
W^r e_{a,i}=-f_i+O(K^{-1/2}),\qquad W^{4r}e_{a,i}=e_{a,i}+O(K^{-1/2})
$$
in norm. The child turn $C$ negates $f_c$ to error at most $\sqrt{8/(K+1)}$ by [RootLayer](../reactivation/ROOT.md), fixes the other $f_i$ by disjointness and fixes every $e_{a,i}$.

Define $S_v=I-2|v\rangle\langle v|$ for a unit vector $v$. With the rightmost turn first put
$$
M_K(a,c)=C W^{3r} C W^r.
$$
The middle $C$ reverses precisely the signal indexed by $c$ to the stated accuracy. The three remaining quarter turns return the signals to the original row. On all other fixed rows $W^r$ and $W^{3r}$ are close to identity, independently of the powers, by [OtherPower](../reactivation/OTHER.md). Each $C$ there approximates its row sign and the two signs cancel. Consequently
$$
\|(M_K(a,c)-S_{e_{a,c}})g\|=O(K^{-1/2})
$$
for any edge unit $g$ whose label and path labels satisfy the [TurnBound threshold](../reactivation/WORD.md) at arity index $K-2$. The constant is absolute. For the fresh label $K$ used inside the proof the direct admitted-root formula applies. No operator-norm approximation on the whole carrier is asserted. The final $C$ matters because otherwise fixed edges at $a\cdot c$ would retain a minus sign.

## 3. Small rotations on two fixed edges

Take $e=e_{a,c}$ and $f=e_{a,d}$ with $d\ne c$, or $f=e_{a\cdot c,d}$. Both labels are below $q$ eventually. Use $B=W_a(q,q+1)$ and $b=Be$. Since the child sum kills $e$, section 1 gives
$$
b=e+2\rho_q w_{a,c}^q,\qquad
\beta_q=\langle b,f\rangle=
\begin{cases}
2\rho_q/q & \text{siblings},\\
-2\rho_q^2/q & \text{consecutive edges}.
\end{cases}
$$
In particular $b\to-e$. For sufficiently large $q$ set $\gamma_q=\arcsin\beta_q$ and $z_q=-(b-\beta_q f)/\sqrt{1-\beta_q^2}$. Then $z_q\to e$ and $b=-\cos\gamma_q\,z_q+\sin\gamma_q\,f$. In the ordered plane $(z_q,f)$ direct multiplication gives
$$
(S_f S_b)^2=R_{z_q,f}(4\gamma_q),\qquad S_b=B S_e B^{-1}.
$$
Both sides are identity on the orthogonal complement. Exchanging the reflection order reverses the sign. Repeat the double product $N_q$ times, with $N_q$ the nearest integer to $|t|/(4|\gamma_q|)$ and order chosen so the increment has the sign of $t$. The angular error is at most $2|\gamma_q|$. Since $|\gamma_q|\sim 2/q$, $N_q=O(1+|t|q)$. The ideal result tends in operator norm to the claimed rotation, by convergence of the two basis vectors and of the angle.

## 4. Positive words and accumulated errors

There is no inverse operation in the protocol. Here is a positive replacement for $B^{-1}$.

Let $V$ be the span of the visible $q$ contrasts and $T$ their isometric transfer to the hidden space, as in section 2. On $V\oplus TV$, $B$ has the same two-dimensional rotation matrix for every orthonormal direction of $V$ and its partner. On its orthogonal complement $B^2=I$. To see this, $D,E$ preserve the active space by the two projection formulas in section 2 and preserve its complement by self-adjointness. The range of $DE(I-D)$ lies in $V$ by [`crossing_span`](../local_global/CrossingSpanDraft.lean). Thus this operator and its adjoint vanish on the complement, so the two projections commute there.

Choose $1\le n\le q^2$ maximizing $\cos(2n\epsilon_q)$, taking the least index on ties. The comparison is finite and rational by the cosine recurrence starting from $\cos\epsilon_q=1-2/q^2$. Among $q^2+1$ points $2j\epsilon_q$ modulo $2\pi$, two lie in the same one of $q^2$ equal intervals. Their positive index difference shows that the maximizing angle is at distance at most $2\pi/q^2$ from zero modulo $2\pi$. It follows that
$$
\|B^{2n-1}-B^{-1}\|_{\rm op}=\|B^{2n}-I\|_{\rm op}\le 2\pi/q^2 .
$$
For the alternative class allowing $(q,q)$ the same $b$ is obtained and $B^{-1}=B$ directly because $E\le D$. The construction above uses only strictly increasing arity pairs.

Set $K=q^4$. Replace $S_e,S_f$ by their respective $M_K$ words. A pointwise estimate alone would not justify iterating $O(q)$ times. The following bound controls exactly the required moving test vectors.

* For any fixed edge unit $g$, the approximation error of either mark is $O_g(q^{-2})$ on $g$ and on $B^{-1}g$. Indeed $B^{-1}=(2E-I)(2D-I)$. Expand each projection of an edge by the four-generation truncation in section 1. In the product $EDg$, applying $E$ to the first error costs at most that error, then the second truncation costs at most $16$ times the individual bound. The resulting finite combination has bounded sum of absolute coefficients, independent of $q$. All new edges lie on paths from $a$ using labels at most $q$. Each truncation increases the maximal path length by at most four, so it remains bounded for each fixed $g$. [`ArityEmbedding.bound`](../../../../Foundation/Tree/TreeFoundation/ArityEmbeddings.lean) sums the successors of the path labels. This costs $O_g(q)$ and the retained edges eventually meet the threshold at $K-2$. Apply the mark estimate to this finite sum and bound the discarded error using $\|M_K-S\|\le2$.
* The same bound holds on $b$ by its one-projection formula and on $B^{-1}b=e$. It also holds with $f$ in place of $g$.
* Every intermediate ideal iterate under $S_b,S_f$, starting from $g$, is $g+\lambda b+\nu f$ with bounded coefficients. Indeed the correction has norm at most two and the Gram matrix has least eigenvalue $1-|\beta_q|$, eventually at least $1/2$. This works for either order and all repetition counts. In replacing $S_b$, the error of $B M_K(a,c) B^{2n-1}$ on such an iterate $y$ is bounded by the inverse error times $\|y\|$ plus $\|(M_K(a,c)-S_e)B^{-1}y\|$. Both are $O_g(q^{-2})$. The corresponding $S_f$ error is bounded directly.

The actual factors are isometries. Telescoping against the ideal iterates accumulates at most $O_g((1+|t|q)q^{-2})$ error. This proves convergence on edge units, then on finite edge sums and on the entire completion by [finite-edge density](../reactivation/LIFT.md). The estimates give convergence uniform for $t$ in compact intervals on each fixed vector. The individual marks cost $O(q^4)$ letters. The positive inverse costs $O(q^2)$, proving the claimed bound. All widths and counts have explicit prescriptions. A simultaneous nonconstructive choice of diagonal thresholds is unnecessary.

## 5. Meaning for the energy and the clock

A quarter turn of the limiting plane sends $e$ to $f$ exactly. The two edge energies along this orbit are $\cos^2t,\sin^2t$. By [GlobalConflict.limit](../frustration/GLOBAL.md), the corresponding signed half-discrepancies in the separate three-versus-three probe are $\cos t,\sin t$. That probe compares alternative prescriptions. It is not a continuous detector built into the word. The total energy stays one.

The whole family of limiting operators satisfies the real group law, with bounded skew generator $Je=f$, $Jf=-e$ and zero elsewhere. At finite $q$ the count rounding, choice of order and positive inverse replacement do not give an exact group. A single run observed after whole double products suffices for $t\ge0$ if the positive order is fixed. The strong limit concerns those samples. It gives no convergence of unsampled intermediate turns.

The construction permits zero speed, reversal, and rescaling of $t$, and permits every such neighboring pair. By composing a finite number of quarter turns along a connected path of edges, one obtains signed permutations for transporting a chosen two-plane rotation to any other fixed edge pair. Finite products preserve strong convergence by isometry. This is expressive power under external control. The calculation does not derive which words run, a physical unit of time, positive energy, Lorentz covariance or an exclusive outcome. On ordinary complexification the self-adjoint generator $iJ$ already has both spectral signs on the active pair.
