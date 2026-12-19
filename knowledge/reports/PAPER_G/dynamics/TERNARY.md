# The ternary count fails the norm continuity test

Analytic proof on the ordinary Hilbert complexification of the real energy space at `8932a488320890b89753a7478fa28312c078131e`. The mixed Gram calculation and the complex dynamics below have not been formalized in Lean.

Take a legal site with `g.arity = 1` (three children), outgoing child 0 and a distinct inlet. Write $t_0$ for the outgoing child of the site and $t_{j+1}$ for child 0 of $t_j$. By `ffBufferWord`, `p3jdSpineWord`, `ffLateralOut`, `p3jbBlock` and `r228_block_reanchor`, the arm mode $X_j$ is the ternary first-child unit evaluation at $t_j$. Put $P=P_{(t_0,0)}$, the binary sector projection. Let $Y_j$ be the binary first-child unit evaluation at $t_j$. Use the common pin $t_0$ without loss by `r252_rebase_pair` and `omegaHaarCompletion_reminimize_rebase`. Let $Q$ project onto the closed span of all $X_j$.

## Mixed Gram entries

At arity $q$ the amplitudes are $A=(1,-1/(q-1),\ldots)$ by R249, `r249_amp_selected` and `r249_amp_other`. On an edge at depth $n$ below a block root, with the outgoing edges at depth zero and initial branch $i$, the drop is

$$
-(1-1/q)q^{-n}A_i.
$$

This follows from `r228_finite_pinned_at`, `r228_blockLift`, G420 `omegaShiftedHaarMode_selected_drop` and G264 `omegaSectorLevelDrop_decay`. G592–593 identify drops with coordinates on orthonormal edge units. These selected edges alone exhaust the unit norm from `r249_eval_unit`, since $(1-1/q)^2\sum_i A_i^2\sum_{n\ge0}q^{-n}=1$. Thus products may be summed over common edges by orthogonal expansion, with absolute convergence by Cauchy–Schwarz.

At equal roots there are $2^n$ common edges per initial binary branch at depth $n$. Summing gives the factor $(1/2)(2/3)\sum_{n\ge0}3^{-n}=1/2$ times the dot product of $(1,-1)$ with $(1,-1/2)$. When $k<j$, the binary ancestor has the same initial branch 0 on both branches of the ternary descendant. Its amplitude pair becomes $2^{-(j-k)}(1,1)$. When the binary root is strictly below the ternary root, the ternary ancestor is constant on each shared shell and binary balance gives zero. Disjoint roots have no common edges. Hence

$$
\langle Y_k,X_j\rangle=
\begin{cases}
3/4 & k=j,\\
2^{-(j-k)}/4 & k<j,\\
0 & k>j.
\end{cases}
$$

Every binary block of the sector off the ray also pairs to zero. A check at depth one gives $\langle Y_0,X_1\rangle=1/8$ but $\langle Y_1,X_0\rangle=0$. Treating the mixed matrix as diagonal would miss the first entry.

## One fixed projection detects arbitrarily fast phases

By `ff_buffer_arm_gram`, the row norm gives $\|QY_j\|^2=9/16+1/48=7/12$. The binary unit blocks are orthonormal and total in the sector by `PHASE_III/Phase3_0103/BinaryBlockReadout.lean`, lines 23–32 and 60–65. Applying that totality test to the finite residual gives

$$
PX_j=\tfrac34Y_j+\tfrac14\sum_{k<j}2^{-(j-k)}Y_k,\qquad
\|(1-Q)PX_j\|\ge\tfrac34\sqrt{5/12}-\sqrt{1/48}
=\frac{3\sqrt5-2}{8\sqrt3}>0.
$$

Extend the count by an arbitrary constant real value $b$ on the complement. Equivalently, set $U_t X_j=e^{itj}X_j$ and $U_t|_{Q^\perp}=e^{itb}I$. This is a strongly continuous unitary group by approximation with finite arm sums plus the complementary vector. Yet

$$
(1-Q)(U_tPU_t^*-P)X_j=(e^{it(b-j)}-1)(1-Q)PX_j.
$$

For integers $j>b$, $t_j'=\pi/(j-b)\to0$ gives the operator norm lower bound $(3\sqrt5-2)/(4\sqrt3)$. Therefore the orbit of this single native projection fails norm continuity in the ambient bounded operators. Invariance of a response algebra is unnecessary for the obstruction. The conclusion concerns this arm and constant complementary generator. It leaves other complementary dynamics open. As a control, the same binary projection fixes a binary arm on this ray, so it commutes with the corresponding constant-complement evolution.
