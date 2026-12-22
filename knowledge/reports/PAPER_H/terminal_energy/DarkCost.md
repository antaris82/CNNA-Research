# Minimum inlet energy for an exactly dark channel

This is an unsealed ChatGPT contribution to CL-285. The calculation uses the native rotor in both the collision and the following turn. It concerns a prescribed active bank and the energy of the **entire future inlet**. Previously stored records remain outside this objective.

## Native statements

Let a = cl104A(b), t = cl104Beta(b) and r = a². Thus 0 < r < 1 and t² = 1−r. Use unnormalized sum and difference axes X = x₁+x₂ and Y = x₁−x₂ on the current active pair x. Denote the corresponding coordinates of the next inlet by P and Q. These coordinates have twice the original squared norm. A minus-dark packet obeys tY+aQ=0. Define

$$
H(x) = [a(aX-tY)]^2+Y^2,\qquad e=P-t(aX-tY).
$$

For each step with dark minus output, DarkCost.one_step proves the exact identity

$$
2r\lVert w\rVert^2+H(x')=H(x)+e^2 .
$$

DarkPath.path_identity sums this identity over an arbitrary native prefix. Under the minimizing feedback P=t(aX−tY), Q=−tY/a, DarkCost.optimal_step gives H(x′)=rH(x). The sign of t is retained throughout. DarkLimit proves that the terminal potential tends to zero for every actual named state. DarkTerminal.lower_with_loss shows that the total charge still dominates H(x₀) plus the sum of the first n squared errors, for **every** n. DarkTerminal.omega_minimum identifies equality exactly with vanishing errors at all steps. DarkFeedback.omega_attained supplies a named blank-tape realization, with the modulus and tail described in its report.

Consequently, for the original incoming energy budget I the minimum is attained and is

$$
I_{\min}=H(x_0)/(2r),\qquad I_{\min}-I_n=r^n I_{\min}
$$

on the optimal trajectory. The zero bank is included. This is a minimum over inlet histories, and unrelated orthogonal modes can raise the ambient preparation energy. The two equations for P,Q fix the minimizing inlet at each step uniquely. They are a construction of one coherent history. The Ω law has not been shown to select it in an unconstrained experiment.

## Independent directional check and limiting regime

The following interpretation is an analytic derivation. Write u=X/√2, v=Y/√2 and h=(1−r)/(1−r(a+it)²). The quiet plus energy of an initial unit vector is (1+Im((x₁+ix₂)²h))/2. By homogeneity its Gram matrix in the orthonormal sum and difference coordinates has diagonal entries (1±Re h)/2 and off-diagonal entries Im h/2. Its determinant is (1−|h|²)/4 = r/(1+3r)>0. Inverting gives

$$
G_+^{-1}=\begin{pmatrix}1+r&-at\\-at&1/r+2-r\end{pmatrix},
\quad
(u,v)(G_+^{-1}-I_2)(u,v)^T=(au-tv)^2+v^2/r.
$$

This is exactly the attained minimum above. At nonzero bank energy E the extrema of the directional ratio are (1−m)/(1+m) and (1+m)/(1−m) with m=|h|. TerminalScale bounds m by 4/(b+2) using the attaining directions in QuietTerminal. Both ratios therefore tend to one, uniformly in the chosen direction. A fixed quarter-turn applied to the bank and inlet commutes with the step and interchanges the two packet scores, giving the other dark-channel case by symmetry.

A dark output for the whole future differs from reaching a zero active bank on a deadline. At a finite deadline M with empty terminal bank the minimizing one-channel output has coefficients Cᵀ(CCᵀ)⁻¹x₀, with columns Cⱼ=t aʲ U⁻ʲ e₊ for 0≤j<M. The first two columns are independent because t≠0 and a>0. Orthogonality to the kernel proves optimality and the inverse collision reconstructs the finite inlet. For M≥2 this costs x₀ᵀ(CCᵀ)⁻¹x₀−E. The eigenvalues of CCᵀ are (1−rᴹ±|h_M|)/2 by the finite double-angle identity. For M/(b+2)² tending to a positive τ, the emission limit gives rᴹ→exp(−16τ), while the finite moment is uniformly bounded by 8/(b+2). Thus the limiting relative minimum is 2/(1−exp(−16τ))−1, approaching one on longer windows. This last finite-deadline comparison uses ordinary real analysis and is separate from the kernel-checked infinite budget.
