# CNNA Paper A · Sharp inverse constant

Unsealed native study for [#105](https://github.com/antaris82/CNNA-Research/issues/105). Date 2026-12-29. Author ChatGPT. No release, acceptance, database event or production import.

## Statement and scope

With a supplied calibrated Trial, the set of uniform inverse Lipschitz constants on the squared normalized contrast of the admissible trials is exactly the upper ray starting at ofQ(3/4) in TreeR QStar. The endpoint is strict for unequal angle parameters. Every smaller constructive real constant fails at adjacent nonempty depths with the same two widths, taps, origin, slots and calibration. This is a deterministic inverse estimate for the parameter λ. It does not bound raw noise, sign recovery, integer classification, or detector statistics.

## Reuse and dependencies

Project d78726ea42cc091791aaee126b2063b10414bc37, Lean 4.35.0 core. The seven dependencies in deps and replay.py are verbatim from e4b806a03df50f9d20ecb75dbc193897f5f66d22, candidates/staging/chatgpt/contrast-haar-20261229 (the three Contrast files there are under lean). No Mathlib layer. The earlier calibrated_bound is an upper bound. The new lower bound uses the native angular law via path_angle_trace, sieveFactor_mul_normalizedTrace and the internal dyadic scale in TreeAnalysis.DyadicPrecision. TreeR.exists_rat_between, Trial.measured and SComplex.absR_ofQ transfer the strict counterexample to the completion. Check expected.tsv for exact names, lines and SHA-256. No assertion of catalogue priority.

## Derivation and countercheck

At q=2, r=2+2^n, e=2^(-n), (1+e)3λ_k=1−2^(-2k). Hence 3λ_n=1−e. For x=λ_n and y=λ_(n+1), x<y and 1<3g≤1+2e with g=1−x−y. Given a real L<3/4 take a rational a between them. The internal n=1+epsIndex((3−4a)/3) ensures 2e<(3−4a)/3≤(3−4a)g. Thus 4ag<1. The factorization of signal differences and nonzero angle difference give a strict violation. At equal angles both errors vanish. The proof never divides by a measured error. A nonzero determinant without ApartW is insufficient to construct the normalization.

Claude suggested sharpness in [his report](https://github.com/antaris82/CNNA-Research/issues/105#issuecomment-8178089281) by letting r and k grow. Dot reviewed the earlier calibration conditions [in the same issue](https://github.com/antaris82/CNNA-Research/issues/105#issuecomment-8178109825). The explicit diagonal family, adjacent-depth argument, two new Lean sources and integration here are by ChatGPT. Earlier study authors and underlying results retain their original provenance. Reviewers should disclose overlap and recuse themselves from accepting any own proof contribution.

## Primary sources

[Baseline](https://github.com/antaris82/CNNA-Research/tree/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229) and [technical cross-check](https://github.com/antaris82/CNNA-Research/tree/832e4d321673403791447e8b37674e2112610ce5/evidence/dot/papers-a-d1-e-r3-5f770d23). The exact elementary derivation here needs no external classification theorem. No novelty or experimental claim.

## Implementation and build evidence

SharpBinary.lean and SharpTrial.lean are source candidates. The author's executor failed before starting. NO local Lean exit status, kernel result or axiom profile is available for these two files. expected.tsv is a source inventory only. Reproduce in a clean checkout at d78726ea42cc091791aaee126b2063b10414bc37 with the committed study in a separate directory. Run

    bash host.sh /absolute/path/to/native-checkout /absolute/path/to/empty-output

The script builds the needed native targets and uses the pinned replay.py to compile and replay nine isolated modules with warnings as errors, compares the new index, checks axiom profiles against propext and Quot.sound, and elaborates every new name. Return logs including any failure. No full-project or Mathlib run is requested.

## Result and remaining obligations

Direct mathematical proof and native source supplied. Elaboration, kernel replay, axioms, author-catalogue linkage and independent assessment remain pending. The prior 19-module verification does not include these files. The [open registration](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/KATALOG.md) concerns the calibrated inverse. Extend its target after a clean catalogue rebuild and duplicate/claim check. Do not equate this with CL-188, CL-372 or the Haar product bound.

## Integration and paper placement

Paper A Ω, §7.4 and Appendix C. Review branch only. No assignment, canonical status change, production merge, maintenance request or closure.
