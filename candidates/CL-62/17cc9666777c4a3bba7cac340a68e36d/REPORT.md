## Statement and scope

CL-62, native base `580dd2076bcc6966868b44f133c7c7b822ffcba8`. For arbitrary `α : Type` and every $n : \mathrm{TreeN}$, the count $\operatorname{succ}(n)$ occurs in `DepthClass α` iff `Nonempty α`. The pointwise image is exactly zero together with every count for which the alphabet is inhabited; the map is surjective iff the alphabet is inhabited. These are propositions: no function selecting a letter or a word representative is constructed.

## Reuse and dependencies

Single import `TreeNumbers.DepthQuotient`. Uses its `ind_cls`, `count`, `zeroD`, and `count_surjective`; the existing `no_positive_count_of_noLetter` is the negative special case, which alone cannot supply an inhabitedness witness constructively. No new quotient, count, order or alphabet equality is introduced.

## Derivation and countercheck

A nonzero-count class is eliminated into `Nonempty α` using the existing quotient induction. An empty representative contradicts the supplied nonzero count. A nonempty representative provides a head letter inside the proposition. Conversely, one letter realizes every count by the existing repeated-letter word. The empty alphabet still realizes zero via the root, so a formulation with no positivity condition at a single arbitrarily chosen count would be false. No `DecidableEq α` or classical choice is used.

## Primary sources

*The Univalent Foundations Program*, *Homotopy Type Theory: Univalent Foundations of Mathematics* (2013), [§6.10, Lemmas 6.10.2–6.10.3](https://homotopytypetheory.org/wp-content/uploads/2013/03/hott-online-207-g21ac918.pdf#page=206): read the distinction between mere surjectivity of the quotient map by proposition-valued induction and recursion of compatible functions. The analogous role here is played by Lean's native `ind_cls`, not by HoTT's higher inductive definition. The source does not prove a CNNA-specific count-image theorem. The concrete gap filled here is the positive inhabitedness direction on the existing quotient, not a new general fact about quotient theory.

## Implementation and build evidence

`PositiveDepthAlphabet.lean` introduces four `DepthQuotient` laws: `nonempty_of_count_ne_zero`, `positive_count_exists_iff_alphabet_nonempty`, `count_image_iff_zero_or_alphabet_nonempty`, and `count_surjective_iff_alphabet_nonempty`. Using Lean 4.35.0, `lake build +TreeNumbers.DepthQuotient` (18 jobs), isolated `lake env lean`, and the four endpoint probes all exit zero. The raw commands and results are in `build.log` and `axioms.log`. No production source, import registry or exporter is changed.

## Result and remaining obligations

Requested constructive equivalence and exact image proved in isolation. No linked child obligation. Independent review and integration remain pending. A computational representative-selection map is outside scope.

## Integration and paper placement

Part F0, under the finite depth quotient and degenerate alphabets. The natural placement is an additive proof section of `TreeNumbers.DepthQuotient` near `no_positive_count_of_noLetter`; this proposal does not change module registration. If rebuild cost calls for a different placement, apply the current approved integration protocol rather than altering the sealed candidate.
