# CL-99: exact rank-one residual on a proper native sibling chart

## Statement and scope

Paper E / EW-RG1, Lean 4.35.0, exact source
`1745986f8e64d0b8b20d5bd4fd9341cb5a9c8488`, Dot claim
`c59a2cd65b5d440fb95c18953e456875`. Let $L$ be a duplicate-free list of
marked actual R249 sibling labels, $r$ its length, $p$ the full arity,
$M$ the native coefficient compression, and $X_L$ the actual rational
sibling chart into the named Haar energy completion. On each listed row
$$
p(I-p^2 M)f=(\textstyle\sum_{j\in L} f_j)\mathbf{1}_L=Jf.
$$
This is equality on the marked chart, not on all labels or outside its
span. On coefficients $J^2=rJ$ and, for a nonempty list, its kernel is
exactly sum-zero and its image is the constant line. The proof gives an
explicit point-indicator input reaching each scalar multiple.

The actual residual $R$ is formed from the native reminimization of the
actual sum of sibling-cut operators, with the same subtraction and
scale. The proof obtains $R X_L f=(\sum_j f_j) X_L\mathbf{1}_L$ and
$R(R X_L f)=r R X_L f$. For $0<r<p$ the actual chart is injective on the
listed coefficients and its collective vector is nonzero. Its residual
therefore has exactly the rational line as image, not just an upper
bound on coefficient rank. If at least two labels are marked, no nonzero
residual in that proper chart equals an actual single-coordinate
vector. For the empty chart the residual is zero. For a full enumeration
in any order it is also zero: its coefficient collective direction
is a null vector of the chart. The kernel of the full chart itself
is exactly the constants.

## Reuse and dependencies

The production statements `LocalStar.Rootless.ff_mc_sibling_compression_row`,
`ff_mc_sibling_chart_compression` and `ff_mc_sibling_chart_energy` bind the
actual operators and Gram pairing. `C99Core` uses the row derivation from
the unsealed `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-RG/RecordResidualDraft.lean`
(SHA-256 `197fb4bb7626424875d701efc17d3ed6a4f52d43f803d8f170385c548b74a3e1`);
the separate selector lemma in that draft belongs to CL-100 and is not
included. `C99Carrier` reuses `c103_actual_chart_zero_coefficients`,
`c103_actual_chart_zero_row`, and `c103_full_collective_zero` from
immutable CL-103 `f9f551556c074550971b4c2fa14e514d`. The relevant
`C103Gram` and `C103Frame` source modules were rebuilt
here, not copied from an unchecked binary. CL-103 is candidate evidence,
not claimed integrated. Current production declarations have the row,
collective, contrast and Gram ingredients, but no direct matching
coefficient-and-carrier residual endpoint was found. CL-93 addresses
cross interaction; CL-95 concerns phase beats; CL-100 is the distinct
powers and coarse-graining obligation.

## Derivation and countercheck

The existing row identity is $Mf=p^{-3}(pf-\mathbf{1}_L\sum f_j)$.
Using $p\ne0$, scale out $p^3$ from the residual; on each listed row
the $pf$ terms cancel. The square identity sums a constant over the
same list. Sifting against a point indicator proves exact surjectivity
onto the constant line. No symmetry-breaking assumption is used.

On the carrier, pair extensionality supplies the chart's additivity,
rational homogeneity, and invariance under coefficient agreement on
the marked list. Apply the actual production compression-to-chart
identity and these laws to transport the row formula. A zero chart
forces $pf_j=\sum_i f_i$ on every listed row; summing forces
$(p-r)\sum_i f_i=0$. On a proper list, this makes the coefficients zero;
applying the argument to a difference gives injectivity. Opposite
point indicators supply an explicit nonzero sum-zero contrast whenever
there are two listed labels. For a full chart, the reused Gram/energy
argument makes the collective vector zero, while the zero row implies
any null coefficient vector is constant. Finite-sum permutation
invariance transfers the canonical full enumeration to every
duplicate-free exhaustive enumeration.

The new exact energy identity is
$$
E(R X_L f)=\frac{r(p-r)}{p-1}\big(\textstyle\sum_j f_j\big)^2.
$$
It is evaluated in the native energy pairing, not inferred from the
Euclidean norm of coefficients. Its zero at $r=p$ is the key boundary
control. On a proper list, if $R X_L f$ with nonzero sum were a multiple
of one point indicator in the chart, injectivity would force that
indicator to agree with the same nonzero sum on every marked label.
Any second label contradicts this.

`exact_control.py` independently constructs the rational Gram and
compression matrices, then evaluates both sides and the quadratic
energy in exact fractions on 1,020 lists at $p=2,\ldots,9$, with 12,280
vectors including signed contrasts, delta inputs, full and empty lists.
These are coefficient/Gram controls, not a physical detector simulation.

## Primary sources

- Leo P. Kadanoff, “Scaling laws for Ising models near $T_c$,”
  [*Physics Physique Fizika* 2, 263 (1966)](https://doi.org/10.1103/PhysicsPhysiqueFizika.2.263).
  Publisher abstract checked: the block sum there is magnetization in an
  Ising model. This motivates the comparison to a collective variable;
  it does not supply an Ω residual law or prove a renormalization flow.
- Florian Dörfler and Francesco Bullo, “[Kron Reduction of Graphs with
  Applications to Electrical Networks](https://arxiv.org/abs/1102.2950)”
  (author preprint 2011; IEEE TCAS-I 2013). The author abstract checks the
  graph-Laplacian Schur-complement setting. The present operator is a
  projected sibling-cut sum and is not identified with a Kron-reduced
  Laplacian. No priority claim or external theorem premise is made.

## Implementation and build evidence

Run `bash replay.txt <scratch-candidate-directory> <source-checkout>`
against the exact detached source above. The script verifies all 10
CL-103 sealed files by SHA-256, records the pinned Lean version, builds
the four registered native dependency targets (1,108 jobs), then
replays `C103Gram`, `C103Frame`, `C99Core`, and `C99Carrier` into a fresh
temporary output directory. Both candidate modules passed without
warnings. `Check.lean` and `axioms.log` cover all 35 declared endpoints:
only `propext` / `Quot.sound` and no Mathlib or proof escapes. Command and
diagnostic summaries are in `build.log` and `dependencies.log`. No full
production build or independent review is claimed.

## Result and remaining obligations

The exact CL-99 claim is implemented, including the actual-carrier
kernel, energy and non-single-coordinate obstruction. No new required
proof obligation was found. CL-100 already separates iteration,
orthogonal label resolution, and dynamic or effective interpretation.
Rank one means one collective direction here, not one selected sibling
or a physical event. Await independent review and subsequent integration
using the accepted CL-103 equivalents.

## Integration and paper placement

Register only after independent verification. Place coefficient statements
after `FoilMultiChannelSpectrum`; place carrier results after the accepted
native sibling Gram/frame statements. Paper E may use the proper/full
contrast to show why coefficient rank is not a physical-record criterion.
Keep the proof on the rational marked charts and do not infer a spectral
or dynamical claim for the full ambient completion. No active production
source or canonical catalogue entry was edited.
