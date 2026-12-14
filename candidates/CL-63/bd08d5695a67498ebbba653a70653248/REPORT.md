## Statement and scope

CL-63 / F158, F169, F170. Native Lean 4.35.0. Claim base dd40aeaf639e836054e1e074dd441592cb9d0552; reservation d2d59fd803220e6dae0648aa8539b15f48ea9405. For any alphabet with decidable equality, an admissible triple with numerator zero exists iff the alphabet contains two provably distinct letters. For any specified native count \(D\), a zero-numerator triple with denominator \(D\) exists iff \(0<D\) and there are two such letters. On the quotient, the same criterion characterizes existence of a class whose canonical fraction is zero. It is not a classification of arbitrary field operations on the quotient.

## Reuse and dependencies

The sole source import is `LocalStar.AlphabetDomains`. The construction composes `TreeZ.mkZ_eq_zero` / `mkZ_eq_zero_of`, the established `pathSum_eq_depth`, `Alph.exists_ne_of_words`, `TriplePath.universal_witness` and `Alph.realization_iff_two_letters`. The normal-form equivalence uses `RatNF.canonQ_mk`, `nf_eqv` and `nf_sound`. The repository search found the stronger all-fractions result, the unary special case and the underlying extraction, but not the packaged single-zero, fixed-denominator and zero-class criteria. No witness search or number representation was rebuilt.

## Derivation and countercheck

Zero numerator means the first two paths have equal depth; admissibility says they are distinct. Decidable letter comparison in the existing word extraction exhibits distinct letters. Conversely a supplied pair suffices to specialize the existing universal witness at any positive denominator; this direction does not need decidable equality. Two zero-numerator configurations have equal quotient classes regardless of positive denominator, by the original cross-multiplication relation; this also needs no decidable equality. The proof checks that the normal form of the zero fraction is the zero fraction itself. Zero alone is thus enough to obtain the previously established criterion for realizing every fraction. The scratch boundary probe checks a binary witness with denominator two, nonexistence of a unary zero witness and impossibility of denominator zero.

## Primary sources

- The native specification is `TreeNumbers.PathTriples` (admissibility, numerator, denominator and universal witness) and `LocalStar.AlphabetDomains` (equal-depth extraction and all-fraction realization).
- Dominique Perrin, “Words,” in M. Lothaire (ed.), [*Combinatorics on Words*, Chapter 1](https://doi.org/10.1017/CBO9780511566097.004), Cambridge University Press, 1997, pp. 1–17. The opening vocabulary supplies the free-monoid and word-length comparison. The particular zero-numerator criterion is about the project's admissible triples and is not stated by that source.

## Implementation and build evidence

One isolated module, `C63ZeroAlphabet.lean`. The registered dependency build completed 22 jobs, the isolated module and all three scratch boundary examples passed, and 11 public axiom probes use at most `propext` and `Quot.sound`. Exact commands, toolchain, source hash and outputs are in `build.log` and `axioms.log`. No built-in integer arithmetic, Mathlib, classical choice, `native_decide`, `sorry`, or raised evaluator budgets. No full-project build or host acceptance is asserted.

## Result and remaining obligations

Candidate ready for independent review, not integrated. No new required sub-obligation. Constructive extraction uses the stated decidable-equality premise. No decidable-equality-free reversal is claimed, and a negative result about zero representations is not a negative result about other hypothetical operations on the quotient.

## Integration and paper placement

Consider integrating adjacent to the existing alphabet-domain results. This is native foundational API consolidation of a consequence of the existing witness theorem, not a novelty or publication claim. No production file or catalogue projection was edited.

