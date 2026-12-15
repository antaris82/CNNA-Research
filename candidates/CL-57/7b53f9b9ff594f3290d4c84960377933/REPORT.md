# CL-57 / P67–P70: joint orbit of two actual sibling rotation planes

## Statement and scope

Exact base `d2ddce5a95755c4f9e7bc38331a48a618341a182`, Lean 4.35.0
and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
For every actual `o : OmegaNode TreeN.zero`, take the first and
second immediate quaternary continuations a,b of the common ternary
cut q, with the original child labels of the existing native theorem.
The same native word `p3psWord o [a,b,q]` preserves two mutually
orthogonal, nondegenerate real 2-planes on the actual named Response
energy carrier. On each plane take the base vector and its canonical
defect vector. The coordinates use the actual completion pairing,
not a new free 4-coordinate model.

The two exact multipliers in the orientation "(base, positive
normalized defect)" are
`z_+ = (25 + 2 i √26)/27` and `z_- = (7 + 4 i √2)/9`.
They are multiplicatively independent. On the specified 4-dimensional
block the powers of the word have closure the rotation two-torus.
Every orbit with both amplitudes nonzero is Haar-equidistributed on
its own fixed-radii torus. If an amplitude vanishes, its coordinate
does not contribute a circle. Haar-equidistribution of these orbits
is not mixing of the corresponding translation.

## Reuse and dependencies

The exact native columns, their diagonal Gram and norm formulas are
`Phase3_0201.FoilR249SiblingRotations.ff_r249_ternary_quaternary_shared_rotation`
(declaration namespace `LocalStar.Rootless`). The underlying projection
formulas are `ff_r249_sibling_reflection_product`,
`ff_r249_sibling_defect_plane`, `r249_eval_pair`, `r249_eval_unit` and
the `r248CEnergy` definition. `p3psWord` is the productive fold of the
listed reflections. Rather than duplicating the private native compression
proof, the candidate exposes its public theorem for the two explicit
planes and proves the *mixed* pairings from the word's pairing preservation.
`Bridge.RealEvaluation` ports the exact TreeR coefficient and pairing.
P67/P70 and ROTATION_REVIEW.md correctly anticipated the special example.
CL-93 treats different interaction/compression questions; CL-94/95
treat common-clock comparisons rather than the two-coordinate torus here.

## Derivation and countercheck

Here the base vectors v,w are e+f,e−f for actual ternary root pair
e,f, with energies 1 and 3. The canonical defects x,y are the
residuals of the sum of the two sibling projections at q.
The exact compression eigenvalues are 1/27 and 1/9, using
`r248CEnergy 1 2 = 2/27` and cross coefficient −1/2. For either
eigenvalue λ let g=λ(1−λ), c=1−2λ. The actual native formulas
give Uv=cv+2x, Ux=−2gv+cx, inner product of v and x zero,
and squared norm of x equal to g times that of v. The two
defect factors are 26/729 and 8/81. To show the simultaneous
orthogonality, apply the exact isometry to each of the four mixed
pairs and expand both arguments with the publicly checked columns.
The resulting homogeneous four-equation system in the mixed
Gram entries has only the zero solution (kernel checked;
independent rational determinant 64/729). In coordinates
a+i√g b, the actual column matrix is multiplication by
c+2i√g, normalized to modulus 1. This is equivalent to taking
the ordered unit bases on each plane; normalization does not
change the signs or the common word.

The two multipliers have rational traces 50/27 and 14/9.
The Lean nonresonance test shows separately that no positive power
is one: if it were, the multiplier and its complex conjugate would
be algebraic integers; their rational trace would have to be an
integer, whereas it lies strictly between 1 and 2. To rule out
a *joint* integer relation, put u=√(−26), v=√(−2).
The polynomial X²+26 is irreducible over ℚ(v): if
(a+bv)²=−26 with a,b rational, then ab=0. If b=0 this is
a negative rational square; if a=0 it requires b²=13. A reduced
fraction m/n with m²=13n² would force 13 to divide both m and n. Thus ℚ(u,v) has an automorphism
fixing v and sending u to −u. For a relation
z_+^m z_-^n=1 it gives z_+^(−m) z_-^n=1. Division and
individual nonresonance give m=0 and n=0. The abstract
division step is checked in Lean; the specific quadratic
field-extension argument here is analytical.

A nonconstant torus character indexed by (m,n)≠(0,0) has
multiplier r=z_+^m z_-^n≠1. Its partial sums along any orbit
are bounded by 2/|r−1|, with the geometric bound checked in Lean;
the normalized means tend to zero. Trigonometric polynomial
approximation proves convergence against every continuous
function to Haar expectation on the two-torus. Nonempty open
sets have positive Haar measure, so the powers are dense.
For a nontrivial character χ as a centered observable in Haar
L², the lag-k correlation is χ(z)^k (or its conjugate by inner
product convention), modulus one for all k. There is therefore
no mixing of this translation and no independence of
successive observation windows implied by boundary-null
single-set frequencies.

The independent exact Fraction control uses the four rational
coordinates of the biquadratic field. It checks oscillator
coefficients, the mixed Gram equation determinant, and
1,369 small integer character pairs with sign operations and
unit moduli. The finite controls do not replace the field argument.

## Primary sources

Hermann Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*,
Mathematische Annalen 77 (1916), 313–352,
https://doi.org/10.1007/BF01475864 . The original is catalogued with
a digitized copy at https://zenodo.org/records/2425535 . The record
and DOI were verified; the scanned article could not be opened here.
The relevant method is testing the nonzero integral frequencies by their
exponential means.
The character argument is given directly on the present two-torus;
Weyl's original criterion does not establish the CNNA multipliers
or their independence. The rational-trace step uses the direct
algebraic-integer argument above rather than assuming a numerical
phase comparison.

## Implementation and build evidence

Exact detached baseline replay: 4,116 targeted dependency jobs, three
isolated Lean modules, and 64 endpoint axiom probes (27 native, allowing
only propext and Quot.sound; comparison allows Classical.choice in
addition). No candidate warnings. The independent 1,369 exact character
controls passed, including the mixed determinant 64/729. See build.log,
dependencies.log, axioms.log and countercheck.log. The specific extension
automorphism, density, Haar limit and correlation interpretation are
analytical. This is not full-project CI or independent review.

## Result and remaining obligations

This settles the stated fixed ternary/quaternary comparison.
It makes no claim about arbitrary sibling pairs, global-operator
closure off the span, genuinely random outcomes, physical time,
or a dynamical origin of a stochastic law. No additional necessary
child obligation was found within this scope.

## Integration and paper placement

D1/classical comparison for P67/P70 with a native binding file.
No production graph changes. Candidate submission, independent
review, countercheck, integration and scholarly peer review
remain distinct.
