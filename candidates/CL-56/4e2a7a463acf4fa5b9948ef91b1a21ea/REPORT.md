# CL-56 / P66: the actual root eta simplex and its reflection group

## Statement and scope

Comparison at baseline `a2a4e901fb8b3d93f2f450fe0ef8f926d2f977c8`,
Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The carrier is the real span of the actual root vectors
`r249Eta o b [c]` for every child of `r248Arity b`; the actual arity
p is at least two. Write V for that block and Pᵢ for the represented
rank-one operator on the i-th root line. Its comparison is the actual
Euclidean energy pairing on these vectors, not an arbitrary metric.
Use Mᵢ=2Pᵢ−I on V, not the conventional opposite reflection I−2Pᵢ.

Finite Lean endpoints establish:
* the exact Gram value 1 on the diagonal and −1/(p−1) off it,
  independence after deleting a child, and the actual full kernel
  consisting of constant coefficient lists only;
* the represented root rank-one formula, exact ordered commutator with
  its Gram coefficient, and the elementary wedge expansion for skew
  matrices;
* the line-reflection determinant sign, the nonintegral rational
  root-of-unity test input when p≥4, and that a three-index alternating
  component tensor in dimension seven invariant under the determinant-one
  two-sign flips is zero.

The following topological classification is an analytical consequence,
not a Lean statement of the Lie-group closure: the closure on V is the
trivial group at p=2, D₃ (six elements) at p=3, SO(p−1) for even p≥4,
and O(p−1) for odd p≥5. For p≥4 the closure of even words alone is
SO(p−1), including in odd arity. Hence there is no nonzero invariant
alternating 3-form for the full represented group on the p=8 block.
It does not exclude G₂ on all CNNA structures or on a smaller subgroup.

## Reuse and dependencies

`Phase3_0099.RankFamilyBridge` gives `p3cw_eta_root_pair`,
`p3cw_eta_rank_actual`, and `p3cw_eta_rank_normalized`; the native
R249 amplitude table gives `r249_amp_selected` and `r249_amp_other`.
`Bridge.FiniteIndexPort` enumerates the actual `Child` without
introducing a second arity, and `Bridge.RealEvaluation` evaluates
native coefficients and injects back using its real section.
`omegaHaarCompletion_pair_self_zero` and the pinned carrier injection
show the constant kernel of the full Gram is also the actual vector
kernel, not just vanishing readings. The native defect/cross-cut wedge
of Phase3_0164 and the primitive-word question in CL-55 concern
different operators. ROTATION_REVIEW.md and P66 give the analytic
starting point; no new production module or primitive word is assumed.

## Derivation and countercheck

For G=(pI−11ᵀ)/(p−1), G a=0 says p aᵢ=S for all retained i, where
S is the coefficient sum. With p−1 retained indices summation gives
pS=(p−1)S, hence a=0. On all p indices the same equations say exactly
that a is constant. Any real coefficient vector enters the actual
block through finite native linear combinations using `realInput`.
Annihilation of all root reads for this combination makes its own
energy zero, which is a genuine zero vector. The first p−1 root
vectors thus form a basis of V, and the last is minus their sum.

For the deleted basis, write G₀ for its nonsingular Gram. A coefficient
matrix S is skew for G₀ iff SᵀG₀+G₀S=0. Equivalently S G₀⁻¹ is a
usual skew matrix. The elementary wedges span the latter space by the
checked expansion; multiplying on the right by G₀ takes them precisely
to PᵢPⱼ−PⱼPᵢ divided by the nonzero pairing Gᵢⱼ. Thus actual pair
wedges span the skew operators on V. This is not a conclusion about
a norm closure on an infinite carrier.

For p=2 the line is the whole block and every Mᵢ is identity. For p=3
the three lines have axes 0, π/3, 2π/3 modulo π. The product of two
distinct mirrors is a rotation by ±2π/3, and adding either mirror gives
exactly three rotations and three reflections, D₃. For p≥4 each
pair MᵢMⱼ acts as identity off the pair plane and rotates by twice the
oriented line angle θ. Its unit multiplier is not a root of unity:
if exp(2iθ) had finite order then exp(iθ) would as well, and
2 cos θ=−2/(p−1) would be a rational algebraic integer, thus an integer.
The actual rational value lies strictly between −1 and 0. An
infinite cyclic subgroup of the circle is dense: any infinite
subgroup has distinct elements arbitrarily close together by compactness,
hence angles arbitrarily close to zero, and equally spaced multiples
of such an angle approximate every angle. This gives each pair-plane
rotation circle in the even-word closure.

Choose the independent pair wedges in the deleted-basis chart. The
product of their one-parameter rotation maps, regarded locally as a
smooth map into SO(V), has at zero the linear map that sums the chosen
generators. It is an isomorphism onto the tangent space of SO(V), so
the inverse function theorem puts a neighborhood of identity in the
closed even-word subgroup. SO(V) is connected (diagonalize an orthogonal
matrix into planar rotations, pairing any −1 lines in the determinant-one
component), so that subgroup is all SO(V). A line mirror has one +1
eigenvalue and p−2 negative ones. It is determinant one for even p,
and adds exactly the other component of O(V) for odd p. In p=8, given
a distinct triple, flip one basis axis of the triple and one outside
it. This lies in SO(7) but negates that component. Repeated-index
coefficients vanish by alternation; an invariant alternating 3-form
therefore vanishes on every triple.

The independent Python control checks exact fractional simplex
coordinates, commutators and determinants for p=2 through p=12,
enumerates both finite edge cases, and checks all distinct
seven-dimensional triple-coordinate sign tests.

## Primary sources

Ivan Niven, *Irrational Numbers*, 1956, chapter on trigonometric
functions at rational multiples of π:
https://www.cambridge.org/core/books/irrational-numbers/D464678EAA195EA1E67A3D6F51429C4F .
The rational-angle restriction here is proved directly by the
root-of-unity algebraic-integer argument, not assumed about an
unevaluated native angle. The finite Gram is obtained from the R249
Lean source, not from a model imported from the literature. The
classical closure argument above is included in full and does not
invoke a global reflection-group classification.

## Implementation and build evidence

The targeted dependency build at the exact detached baseline passed
(4,047 jobs). Three isolated Lean modules and the check file replayed
without candidate warnings. All 29 endpoint probes were axiom free or
used only propext, Classical.choice and Quot.sound. The 6,670 exact
rational controls passed. See build.log, dependencies.log, axioms.log
and countercheck.log. The topological argument is outside Lean. This
is neither full-project CI nor an independent review.

## Result and remaining obligations

This compares represented root-line mirrors, which need not be
individual admissible primitive response letters. Full-Ω or
primitive-word closure is not asserted. Existing CL-55 and CL-37
address separate global and synthesis scope. No new blocking child
was identified within the stated fixed root-block problem.

## Integration and paper placement

Classical comparison layer for P66. No production source changes.
Independent review, mathematical countercheck, integration and
external scholarly peer review remain distinct.
