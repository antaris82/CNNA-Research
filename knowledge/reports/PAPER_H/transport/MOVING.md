# When preparation and comparison change together

[MovingReadDraft.lean](MovingReadDraft.lean) · [Fixed comparison](../frustration/GLOBAL.md) · [Escaping edges](../frustration/ESCAPE.md)

The fixed-state identity cannot simply be substituted into a changing-state limit. Work on one pin $p$. Require $\|X_n\|^2=1$ and a specified weak limit $x$, meaning convergence of all fixed pairings. The three comparison arities satisfy $q_n\le m_n\le l_n$ and $q_n\to\infty$. Use the three-versus-three comparison of CL-239 at the **same index** as the input $X_n$. It compares two alternative outputs from this input. It does not sample a second time point.

For every fixed edge $e=(v,c)$, `MovingRead.diagonal` gives
$$
\delta_n(v,c;X_n)\ \longrightarrow\ 2\langle x,e\rangle .
$$
For a test $Y_n\to y$ in norm, Cauchy–Schwarz bounds the error of using $Y_n$ instead of $y$ by $\|Y_n-y\|$ (`tail`, `variable_test`). Let $A_n$ be any isometries preserving the pairing and converging strongly to a self-adjoint involution $V$. Then $A_n V y\to y$ strongly, so testing $A_n X_n$ against $y$ gives the same limit as testing against $A_n V y$, namely $\langle x,Vy\rangle$ (`moving_iso`). Apply this to each triple and move the common cut onto the edge test (`read_row`).

For the resulting limiting discrepancies $d(e)$, `visible_total` proves
$$
\sup_{F\ \mathrm{finite}}\sum_{e\in F}(d(e)/2)^2=\mathcal E(x).
$$
The weak limit may have energy below one. This statement takes fixed-coordinate limits before the supremum. The exact energy along the sequence stays one. In particular, if [the single-star orbit](CLOCK.md) has weak limit $\cos(s)e$ on the chosen input, the visible total becomes $\cos^2s$ and the difference is $\sin^2s$. Recovery at a later sampled time requires the degrees of freedom absent from that weak limit. It does not prove dissipation, a collapse or a detector theorem.
