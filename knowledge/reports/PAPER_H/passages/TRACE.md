# Which readout retains one eighth?

Use the invariant four-dimensional space $L=\operatorname{span}(H,K,c,t)$ of [JOINT](../transport/JOINT.md) at a single strict triple $q<m<l$. The fixed residual $b$ is excluded. On this space consider the signed scalar
$$
\tau_j=\tfrac14\operatorname{tr}(U^j|_L)
=\tfrac12\big(\cos(jf)+\cos(js)\big).
$$
The equality holds because the two rotation pairs each occupy two dimensions. The functional is the unique real linear functional on **all** endomorphisms of $L$ taking $I_L$ to one and unchanged by orthogonal conjugation. In any orthonormal basis, sign flips force its value on off-diagonal matrix units to vanish and permutations force all diagonal matrix units to receive $1/4$. The requirement is an extra symmetry of the readout, distinct from relabeling the entire tree. Restriction to polynomials in $U$ alone would allow unequal spectral weights.

## Reconstruction from a fixed probe

With the paired-orbit model assumed, the known start and four subsequent signed returns at the same fixed edge determine $B,C$ by [moment inversion](../transport/FILTER.md). Put
$$
d_0(z)=1,\quad d_1(z)=1-z,\quad
d_{j+1}(z)=2(1-z)d_j(z)-d_{j-1}(z).
$$
Reduce $d_j(z)$ modulo $z^2-Bz+C$ to $u_j+v_j z$. At the two roots the unreduced polynomial gives the two cosines. Hence $\tau_j=u_j+v_jB/2$. This uses rational arithmetic without extracting angles. Ill-conditioning of the initial inversion at large arity remains.

## Refinement and domain

Use the [first crest](SCALE.md) of the signed edge record. For any increasing triple sequence with $q\to\infty$, the same geometric sums give
$$
\overline\tau=\tfrac12\cos(ns)+O(q^{-1/2}),\qquad
\overline{\tau^2}-\overline\tau^{\,2}=\tfrac18+O(q^{-1/2})
$$
uniformly in the window start $n$. The one-eighth limit survives arbitrary grouping **for this processed readout**. The squared trace signal generally differs from both the fixed edge energy and the average of squared responses over a basis. For a common angle calibration one still needs to compare phases on different histories. The four-space varies with the triple. Its normalized trace defines neither a trace on the whole completion nor a physical preparation or law of execution. [trace_check.py](trace_check.py) compares the reconstruction with rational four-dimensional matrix powers.
