# CL-102 / Paper E EW-RG4: removing one actual R249 child read

## Statement and scope

Baseline `b6c9e8ffce7be3c5b8f725dc8572c10c2022dbc7`, native Lean 4.35.0,
with no Mathlib comparison. Let A be a balanced rational amplitude
table on the actual R249 root block of arity p, and let v_j be the
native R249 child vector whose j coordinate is one. Then
D=A−A_j v_j is balanced and D_j=0. The actual named energy pairing
of its realized block with v_j is zero, and the actual energy of
A is E(D)+A_j². In any such zero-read splitting the scalar must
be A_j and every child coordinate of the remainder is unique.
Uniqueness concerns the real chart coordinates; unused values of a
table outside the child alphabet do not label extra state variables.

For adjacent **actual** arities p−1 and p (p≥3), native padSucc
is a bijection from the old balanced child table onto the new
zero-read hyperplane at the canonical last child. For every pair
of balanced old tables, the new actual pairing of the padded blocks
is (p−1)²/[p(p−2)] times the old actual pairing. The common positive
factor specializes to the energy factor. The inverse is restriction
along Child.inclSucc, with both compositions checked. In p=2 the
zero-read balanced space is zero; a one-coordinate predecessor is
only a table boundary, not an actual R249 normalization at p=1.

## Reuse and dependencies

The read and metric are the actual `r249_eval_pair`,
`r249_block_pair_same`, `r249_table_pair`, `r249_amp_selected`
and `r249_amp_balanced` of R249_BlockPairing. The energy comparison
uses the actual completion energy/pairing identity, not a freely
normalized Euclidean norm. CL-60 `ChildModule.PaddingDefect.dot_padTo`
supplies the preserved *unweighted* dot product, whereas the
normalizing change is calculated from R249.
The exploratory RecordComplementDraft supplied the first removal
identities. Its exterior-read and multi-cut statements are different
duties (e.g. CL-103) and are not duplicated here.

## Derivation and countercheck

The selected diagonal amplitude is one, so evaluation at j kills
the remainder and fixes the coefficient in any decomposition.
R249's table pairing with v_j reads the j coordinate exactly;
hence the remainder and removed vector are orthogonal. Its normalized
self-pairing is one, proving the actual energy decomposition by
bilinear expansion. This checks the energy consequence of a
coordinate split, not a time step or a dynamical implementation.

Native Child.decomp splits the successor alphabet into the old
subsequence with preserved indices and a new last child. A zero
last entry ensures that restriction followed by padding is identity,
and padding followed by restriction always is identity.
The unweighted dot product and zero sum survive. R249's metric is
that dot product multiplied by (1−1/p); dividing the new factor
by the old factor (1−1/(p−1)) gives the claimed conversion.
The implementation avoids dividing by zero in the binary boundary
by making that boundary a separate native theorem.

The independent Fraction check expands the actual diagonal and
off-diagonal amplitudes and the R249 metric on exact rational
fixtures through arity 26, including all child labels and the
binary boundary.

## Primary sources

R. J. Duffin and A. C. Schaeffer, *A Class of Nonharmonic Fourier
Series*, Transactions of the AMS 72 (1952), 341–366,
https://doi.org/10.1090/S0002-9947-1952-0047179-6 . Bibliographic
metadata checked; original full text not consulted in this run.
This is historical frame context, not the source of the R249
finite projection or normalization law, which are derived directly
from the named native Lean endpoints.

## Implementation and build evidence

Exact detached baseline: 848 targeted dependency jobs, two isolated
Lean modules and 31 public axiom probes, with only propext and Quot.sound
allowed. The candidate replay produced no warnings. All 7,480 exact
rational controls passed. See build.log, dependencies.log, axioms.log
and countercheck.log; this is not full-project CI or independent review.

## Result and remaining obligations

No actual inter-anchor time evolution, coupling mechanism, selector
or detection event is inferred from the padding comparison. This
is a one-child configuration result. The multi-cut deficit and
positive-budget decision problems are already recorded separately
(CL-103 and CL-105). No additional required child is identified.

## Integration and paper placement

Native Paper E EW-RG4 candidate only, without changes to production
modules. Independent review, integration and release are separate.
