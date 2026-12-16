# The CL-32 four-point error lower bound is attained

## Statement and scope

Change `CR-dot-f579d47818ae4500899e5bf617b3ec52`, claim
`704296e69f654d4495c9941e5005294d`, source
`fe4d21dd4f795992adaaa5b59f8276db39d5b82a`. Native Lean 4.35.0.
For the integrated A01 four-terminal resistance witness, there are four freely
chosen actual words on the binary primitive tree and one positive uniform
scale such that the worst absolute error on the six pairs is exactly
$2048/305$. This attains the lower bound previously established by CL-32
in the real comparison. It is not a same-address or fixed-hull embedding;
the four comparator addresses are deliberately chosen afresh.

## Reuse and dependencies

This is the replacement attempt after the independent review at fe4d21d.
The reviewer confirmed the mathematics and replay, but rejected the
handwritten built-in number references. The previous sealed attempt
7017ef5f… is untouched. All numerals in the new mathematical code are
TreeN values assembled by successor, addition or multiplication (with
twoPow for the dyadic denominator); q and z use only native casts. Word
repetition is UnaryPath.iterate. Nested Option.elim is used in the two
table wrappers so no generated sparse matcher introduces a direct Nat
constant. Mathematical statements, comparator words and witness values
are unchanged.


The exact integrated A01 resistance is `A01.resistance`, built from
`A01.inverseNumerator` and `A01.normalizer`. The registered
`Phase3_0211.A01BinaryCalibration` proves that the underlying grounded
operator is the actual R249 fixture, in particular
`a01_response_grounded_right_inverse` and `a01_fixture_voltage_drop`.
The comparator uses `LocalStar.FTree.globalR`,
`globalR_lca`, `diverge_last` and `depthQ_eq_natCast`, not a supplied
distance matrix. CL-32's existing `a01_separation` supplies the separate
general lower bound; the new native witness does not import Mathlib,
nor re-prove the lower-bound theorem.

## Derivation and countercheck

In root-outward notation take
$A=L^{38}$, $B=R^8$, $C=RRL\,R^{56}$, and $D=LLR\,L^{56}$.
The native words are child-first, so the file stores the reversed
lists. The lowest common ancestors of AD and BC are respectively
$LL$ and $RR$; each other listed pair diverges at the root. The six
primitive `globalR` values, in order AB, AC, AD, BC, BD, CD, are
$(46,97,93,63,67,118)$, obtained from the two divergent tail lengths
at each pair, rather than evaluating an arbitrary network matrix.

Let $s=512/305=1/\mathrm{A01.normalizer}$. Using the actual inverse
entries, the six A01 distances are $s(50,93,93,63,63,122)$.
The identity `sharp_scale_exact` is proved using the native dyadic
successor equation and $\mathrm{normalizer}=610/1024$. The absolute
errors are consequently $s(4,4,0,0,4,4)$. In `sharp_attainment` the six
errors are all at most $e$ if and only if $2048/305\le e$, so there is no
assertion about an approximate or unattained infimum. The previous
four-point lower bound is sharp for this class with free vertices and
one common scale. This does not make the A01 resistance a tree metric:
the optimum is strictly positive.

`controls.py` independently compares all six root-outward path counts,
six response values from the numerator submatrix, and six scaled errors
using Python exact fractions. It confirms the attained maximum.

## Primary sources

Peter Buneman, [“A Note on the Metric Properties of Trees,”](https://doi.org/10.1016/0095-8956(74)90047-1)
*Journal of Combinatorial Theory B* 17 (1974), 48–50. The [author-hosted original scan](https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/metricproperties.pdf), p. 48,
describes the four-point condition and the metric of a positively
weighted tree. That characterization provides context for CL-32's
lower bound; it neither supplies this A01 fixture nor establishes the
explicit attaining words above.

## Implementation and build evidence

Run `bash replay.txt <scratch-candidate-directory> <source-checkout>`
against the exact detached source. The registered dependency build completed
854 jobs. The isolated candidate and axiom probes run on Lean 4.35.0.
The temporary module inspection recipe in CarrierProbe.txt mirrors the
direct number-root rule of the official audit, scoped to the isolated
Sharp module (including private helpers and handwritten matchers). It
checks both declaration types and bodies; no new registered audit module
is included. The carrier and axiom logs record the clean pass.
Small integer table identities continue to use proof-producing kernel
decision, not native_decide.

## Result and remaining obligations

The exact attainment companion is implemented, with independent review
pending. It neither changes the earlier sealed CL-32 claim nor opens an
unrequested bound for comparisons restricted to the original addresses.

## Integration and paper placement

Register only after independent verification. Place it next to the A01
fixture and the CL-32 lower-bound reference so that the native attaining
configuration and the general comparison bound remain independently
auditable. No global, physical or dynamical claim is made.
