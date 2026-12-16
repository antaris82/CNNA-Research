# CL-57 — Joint independence, Haar equidistribution, and no mixing

## Statement and scope

For the common native response word in the sealed CL-57 attempt, the two ordered orthogonal rotation planes have exact comparison multipliers
\[
  z_0 = 25/27 +(2\sqrt{26}/27)i,\qquad
  z_1 = 7/9 +(4\sqrt 2/9)i .
\]
This follow-up proves \(z_0^m z_1^n=1\) only for \(m=n=0\) in \(\mathbb Z\), not merely nonresonance on the separate planes. The resulting simultaneous rotation, identified with translation on the product of two unit additive circles, equidistributes with respect to normalized product Haar measure from every initial phase, tested against every continuous complex observable. Its forward orbit is dense. Every nonconstant Fourier character has zero spatial mean and a lag correlation of modulus one, so this translation does not mix in the Haar measure sense.

## Reuse and dependencies

The sealed claim \`7b53f9b9ff594f3290d4c84960377933\` is unchanged. Its native module and real-comparison bridge established the two actual word actions and orthogonality. This attempt imports its scalar module as an immutable dependency, using the exact multiplier values, unit norm, individual nonresonance and finite geometric estimate. The replay verifies all sealed artifact hashes and freshly compiles that scalar dependency plus the two new modules. The old native and real-direct word representations are cited as sealed dependencies, not presented as newly built in this replay. The torus step is explicitly bound back to both exact multipliers by \`jointStep_toCircle\`.

## Derivation and countercheck

Use rational coordinates \(a+i b\sqrt d\) for the corresponding \(d=26,2\). Multiplication preserves each such form, and conjugation negates \(b\). Unit modulus identifies inversion with conjugation, so these coordinates hold at all integral powers. An assumed mixed relation gives equality of the two opposite powers. Their imaginary parts must coincide. Since \(\sqrt{26}=\sqrt{13}\sqrt2\) and \(\sqrt{13}\) is irrational, a coincident imaginary part must be zero. A real unit-modulus complex power has square one. The existing individual no-root results then force both integer exponents to vanish. This replaces the earlier conditional field-involution route; the proof does not assume an automorphism or a numerical rationality test.

For any nonzero character, the existing geometric estimate bounds the norm of the unnormalized sum by \(2/|z_0^m z_1^n-1|\). Consequently its normalized mean tends to zero; the zero character has mean one. Mathlib's torus Fourier basis density gives uniform approximation by finite linear combinations of characters. Both the empirical-mean maps and the Haar integral are bounded by the supremum norm, so the same limit holds for arbitrary continuous tests. Haar translation invariance gives the translated statement. Density follows by testing a nonnegative continuous function supported in a missed open ball: its empirical means would vanish, whereas its Haar integral is strictly positive. Finally, the centered Fourier correlation simplifies exactly to the corresponding character of the \(k\)-step torus translation, which has modulus one.

## Primary sources

H. Weyl, “Über die Gleichverteilung von Zahlen mod. Eins,” *Mathematische Annalen* 77 (1916), 313–352, [DOI](https://doi.org/10.1007/BF01475864) and [digitized original](https://zenodo.org/records/2425535). The original record was checked; the contribution used here is the character-mean method, not any assertion about the CNNA multipliers. The Lean proof uses the pinned Mathlib multivariate Fourier density theorem and proves the required approximation passage on the actual circle product.

## Implementation and build evidence

Comparison only, pinned to main source \`ad6379c794c89d4901cb0e911645cc468c12c506\`, Mathlib \`56a005855ea17e0b0958f73ec801ae140b0a1679\`, Lean 4.35.0. Targeted build: 3,627 jobs. One sealed scalar dependency and both isolated modules passed with no warnings; 13 public probes used at most propext, Quot.sound and Classical.choice. See replay.txt, build.log and axioms.log.

## Result and remaining obligations

This candidate discharges both parts of the reopened scope: actual joint integer nonresonance and joint Haar equidistribution plus density. The result is a statement about simultaneous normalized coordinates when both plane components carry phases; it does not posit a phase for a vanishing component. The separate correlation endpoint explicitly excludes the inference from equidistribution to mixing or random independence. No physical time, detector outcome, or Born sampling mechanism is claimed.

## Integration and paper placement

CL-57 comparison continuation for the common-word two-plane result. Integrate with the exact sealed carrier/word proof, retaining independent replay and countercheck before closure.
