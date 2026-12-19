# Attainability of three consecutive zeros under the same CL-107 word

**NativePhaseSharpDraft.lean** proves that the upper bound in NativePhaseDurationDraft.lean is sharp at every arity $P>2$ and for every distinct marked pair. Fix the two sibling reflections in order, followed by the base reflection. Call the word $U$. The signed base readings are $A_n=\langle v_i,P_0U^nz\rangle$ and $B_n=\langle v_j,P_0U^nz\rangle$. These scalar tests do not represent full detector events.

For either sign write $v=v_i\pm v_j$, $x=(I-P_0)\sum_{a=i,j}P_av$, $c=1-2\lambda$ and $d=2\lambda(1-\lambda)$. Here $\lambda_+=(P-2)/P^3$ and $\lambda_-=1/P^2$. The actual CL-107 action is

$$
Uv=cv+2x,\qquad Ux=-dv+cx.
$$

Consequently $w=dv+cx$ has base projection $dv$ and satisfies $P_0Uw=0$. Both $d_+$ and $d_-$ are positive for $P>2$. The actual sibling Gram identities give the initial readings $(a,a)$ on $w_+$ and $(b,-b)$ on $w_-$, with

$$
a=d_+\frac{P-2}{P-1}>0,\qquad b=d_-\frac{P}{P-1}>0.
$$

Choose the single initial state $z=bw_+-aw_-$. Its readings are $(0,2ab)$ at tick zero. At tick one the entire base projection vanishes. The exact recurrence then gives $(0,-2ab)$ at tick two and $A_3=-8ab/P^3$ at tick three. In particular the first signed coordinate has exactly three consecutive zeros before returning. The Lean endpoint ff_phase_three_dark_attained proves the initial zero and nonzero tests, the vanishing base projection, the third zero and the nonzero return. The displayed explicit amplitudes follow by substitution into the checked recurrence.

This is an existence result for a prepared state. The preparation uses a fixed ratio of amplitudes as well as a relative sign. No switch, interruption or intermediate projection acts on the orbit. At the middle tick both marked readings vanish, so the example does not give three consecutive ticks with the competing reading continuously nonzero. The sign of a reading is retained for the recurrence. The example alone assigns no statistical weight to this preparation.
