# Fixed CL-107 dynamics and the duration of a dark interval

**Scope.** NativePhaseDurationDraft.lean uses the existing ordered reflection word for two distinct marked siblings followed by the base reflection. It acts on the entire named Haar completion. No intermediate projection is inserted as an intervention. No detector feedback, threshold, sampling schedule or coupling to CL-104 is assumed.

Write $U$ for this word and $P$ for the arity. The signed readings are $A_n=\langle v_i,P_0U^ny\rangle$ and $B_n=\langle v_j,P_0U^ny\rangle$, where $P_0$ is the base projection and $v_i,v_j$ are the actual sibling evaluation vectors. They test two directions of one regional projection. Vanishing of one signed coordinate does not imply a dark entire region or absence of clicks.

The same word acts on the collective and difference modes. For either mode put $v=v_i\pm v_j$, $x=(I-P_0)\sum_{a=i,j}P_av$ and $c=1-2\lambda$. The actual CL-107 action and preservation of the pairing give, for every ambient state $y$,

$$
\langle v,Uy\rangle=c\langle v,y\rangle-2\langle x,y\rangle,
\quad
\langle v,U^2y\rangle+\langle v,y\rangle=2c\langle v,Uy\rangle.
$$

The first equation exposes the second quadrature. These are the unscaled tests corresponding to the fixed phase read, so this route avoids dividing by a chart calibration. The eigenvalues $\lambda_+=(P-2)/P^3$ and $\lambda_-=1/P^2$ imply $d=c_+-c_-=4/P^3>0$. With $c=c_++c_-$ the two scalar recurrences recombine to give the exact equations

$$
A_{n+2}+A_n=c A_{n+1}+d B_{n+1},\qquad
B_{n+2}+B_n=c B_{n+1}+d A_{n+1}.
$$

In particular two adjacent zeros of $A$ imply $A_{n+2}=d B_{n+1}$. On squared readings this gives $A_{n+2}^2=(16/P^6)B_{n+1}^2$. The equality for amplitudes is verified in Lean. Squaring it is an algebraic corollary. Three consecutive zeros of one test force both tests to vanish at the middle tick. Four consecutive zeros force both tests to vanish from the first of the four ticks onward. Conversely, joint darkness implies the four zeros. This statement can be restarted at any tick by taking the current state as the input. In particular a persistently positive squared reading in one direction excludes three consecutive zero readings in the other.

The duration here concerns exact zeros in a specified signed read under the fixed word. The result does not bound the number of ticks below a positive tolerance, establish an interaction stop, identify an autonomous detector duration, or equate the two modal planes with two O6 ground states.

**Lean anchors.** ff_phase_mode_rule, ff_phase_sum_difference, ff_phase_cross_pos, ff_phase_cos_split, ff_phase_marked_recurrence, ff_phase_actual_reentry and ff_phase_actual_four_dark. The assumption of distinct markings is explicit. No two-dimensional approximation to the global state is used. The result also covers degenerate arity two without claiming a nonzero collective chart in that case.
