# Exact range and kernel of the return to a visible sector

[CrossingSpanDraft.lean](CrossingSpanDraft.lean) imports [StarCompressionDraft.lean](StarCompressionDraft.lean) and `Phase3_0201.FoilR249CrossingRange`. All draft identifiers below have the prefix `LocalStar.Rootless.StarCompression.` The proof takes place in `OmegaHaarNamedEnergyCompletion p`, where the Lean variable `p` denotes a node. Here $q=k+2$ and $r=m+2$ denote arities with $q<r$.

Let $D$ be reminimization in the $q$-sector at the given node. For each of its $q$ visible children let $F_i$ be reminimization at the child with arity $r$. Write $E=\sum_{i<q}F_i$ for `star`, $w_i$ for the root evaluation modes, and $W$ for all vectors $z=\sum_{i<q} f_i w_i$ encoded by `visible`. The finite sum is an explicit choice of children.

## What can return from an unobserved vector?

For $Dx=0$, `crossing_child` and `crossing_exact` prove

$$
DF_i x=\langle x,F_iw_i\rangle w_i,
\qquad
DE x=\sum_{i<q}\langle x,F_iw_i\rangle w_i .
$$

`LocalStar.Rootless.ff_r249_middle_contains_crossing` puts $DF_ix$ in the middle eigenspace. The native `LocalStar.Rootless.r249C_path_rank_one` identifies this space for a singleton path. The path normalization is one. Self-adjointness moves both projections to the test vector, where $Dw_i=w_i$. The coefficient map `crossing_coeff` is thus explicit. It does not depend on choosing a basis for a family of linearly dependent vectors.

The converse also holds. Put $g=(r-q)/(q(r-1))$, $n=1/\sqrt{g(1-g)}$ and $Tz=n(gz-Ez)$ on $W$. In Lean, `normalizer` and `transfer` implement $n$ and $T$. For every $z\in W$, `crossing_preimage_zero` and `crossing_preimage_exact` construct $x=-nTz$ satisfying $Dx=0$ and $DEx=z$. They use `transfer_zero`, `star_transfer`, `compression` and the identity $n^2g(1-g)=1$ from `normalizes`. Thus `crossing_image` proves

$$
DE(\ker D)=W.
$$

On $\ker D$, `crossing_adjoint` gives $\langle x,Tz\rangle=-n\langle DEx,z\rangle$. Taking $z=DEx$ in the reverse implication gives `crossing_kernel`,

$$
\{x\in\ker D : DEx=0\}=\ker D\cap (TW)^\perp.
$$

The formal statements quantify over arbitrary real coefficients and arbitrary vectors of the completion. They require no inverse of a Gram matrix. At $q=r$ the normalization used in the converse degenerates.

## Consequence for restriction

Two inputs with the same $D$-view can produce any prescribed difference in $W$ after one application of $E$. Their projected difference is insensitive to the part perpendicular to $TW$ inside $\ker D$. The image and kernel statements concern a single finite star. They do not determine whether an autonomous global dynamics selects $E$, its repetition rate, or another family of operations.

All nine theorems compiled with Lean 4.35.0. Separate `#print axioms` queries reported `propext` and `Quot.sound` for each theorem.
