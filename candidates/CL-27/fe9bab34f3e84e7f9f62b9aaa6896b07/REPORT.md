# CL-27 / P25: rational composition obstruction on the R249 Gram

## Statement and scope

For every native base `o : OmegaNode TreeN.zero` and every admissible word `w` of the indicated arity, the actual balanced R249 block at `(o,w)`, augmented by an orthogonal rational coordinate of squared norm one, admits no additive-in-each-variable product with that coordinate's unit as a two-sided unit and multiplicative squared norm. The two endpoints are `LocalStar.CNNA27.actual_four_no_composition` and `LocalStar.CNNA27.actual_eight_no_composition`. The finite chart is exhaustive and injective on the actual named block; it does not omit any balanced child coordinate. Additivity suffices: rational homogeneity, associativity and alternativity are not additional premises. The augmentation and designated unit are hypotheses, not a derivation of a global longitudinal unit. This is native `QStar` with its exact `TreeR.ofQ` energy image, not a theorem about an arbitrary real completion or primitive response-word realization.

Claim `fe9bab34f3e84e7f9f62b9aaa6896b07`; base `297ae88ced17d08cb34bd8ac574d307177a24c5f`; baseline `1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9`; replay head `a73d8f39eab1d2956077c6514caf0e504445df9a`. The authenticated comparison from base to replay head contains only the CL-27 reservation and Claude's CL-21 review event; Lean sources and configuration are unchanged.

## Reuse and dependencies

- `LocalStar.Rootless.r249_block_pair_same` in `RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing` provides the actual energy pairing on balanced child tables: `(1−1/q) sum_j x_j y_j`. `r249_eval_pair` identifies each valid child coordinate by pairing with an actual evaluation vector. `r249_p_minus_one` gives the scaling factor after the rational chart change.
- `LocalStar.Rootless.p3cx_block_congr` and `p3cx_block_add` in `Phase3_0100.RankBlockSpan` identify two ambient extensions with the same finite child table and certify additivity on the named block. `FinSum.sumC_first` supplies exactly the native child enumeration, carried into the finite certificate indices by explicit inverse maps. The `Fin` and `Nat` indices enumerate only the proof tables; scalar calculations use the constructed `TreeZ` and `QStar`.
- `LocalStar.FiveSq.z_parity`, `z_even_ne_odd`, `absN_double`, and the denominator-clearing pattern of `five_not_square` supply the constructive nonsquare proof. The search also compared `Phase3_0137.TwoNonSquare` and the existing `fT_gram_det` endpoint; the former certifies other square classes, while the latter is a different finite coordinate metric. Neither rules out multiplicativity on this augmented R249 form. No equivalent native Pfaffian proof was found.
- `LocalStar.PolyId.polyCheck_sound` is reused for ring identities. The one large degree-four certificate uses the same signed monomials and evaluation lemmas: stable partitioning by finitely many key bits is a permutation, so regrouping accelerates cancellation without changing evaluated sums. The kernel checks the resulting equality proof. The elaborator is a proof synthesizer, not a new scalar domain or oracle.

## Derivation and countercheck

For q = 4 or 8, use the rational Walsh contrast matrix H with H² = q I, H = Hᵀ and a constant row of ones at index zero. Drop the constant input coordinate in the balanced block and put it on the norm-one line. Therefore the exact actual squared norm in the chart is

```text
N(x) = x_0² + p sum_(j>0) x_j²,  p = q−1.
```

All balanced tables are covered: inverse transformation is H/q on the balanced block, with zero constant coefficient. The norm calculation is an exact use of R249, since `(1−1/q) q = q−1`; it is not the counting norm alone. In the difference basis of the P25 review the Gram is `(p/q)(I + 11ᵀ)`, with determinant `q(p/q)^(q−1)`; the Walsh determinant differs by the square factor `q^(q−2)`. The diagonal Gram determinant in the certified chart has square class 3 or 7, not 1; the factors are 3³ and 7⁷ (formal nonsquare certificates `gram_four_discriminant_nonsquare` and `gram_eight_discriminant_nonsquare`). This does not rely on treating dimension 4 or 8 as an existence criterion over the rationals.

Let e be the designated unit and u the first contrast vector. Polarizing N((e+u)x) = (1+p) N(x) makes left multiplication by u skew for the norm pairing; polarizing N(ux) = p N(x) makes it a p-similarity. Columns belonging to the other q−2 coordinates have zero e and u coefficients. Thus their matrix A satisfies Aᵀ = −A and Aᵀ A = p I in those coordinates, by exact `a_skew` and `a_gram`. In size two a single off-diagonal entry then squares to p. In size six put K = Padj(A); the finite cofactor certificate proves AK = Pf(A) I. Multiplying by Aᵀ gives K = (Pf(A)/p) Aᵀ. The exact degree-four identity used to compare norms of these same matrices is

```text
F(A)^2 = 4 F(K) + 2 F(Aᵀ A),   F(M) = sum_ij M_ij².
```

Substitute F(A) = 6p, F(Aᵀ A) = 6p² and F(K) = (Pf(A)/p)² 6p. Since p is nonzero, this gives the rational root `(Pf(A)/p)² = p`. This is a finite Pfaffian proof of the required square obstruction; the candidate does not add a general determinant or Pfaffian library. In `TreeZ`, `m²=(4r+3)n²` forces even m and n: mixed parities fail, and when both are odd their squares are one modulo four, contradicting the coefficient three. Halve and descend on denominator size. Clearing the positive native denominator excludes roots for p = 3 and 7.

Checks on scope: if one silently uses the counting metric rather than the R249 metric, `q−1` is lost. If scalar coefficients are extended to the reals, rational nonsquareness no longer gives a contradiction. The proof does not rule out an unrelated multiplication with nonmultiplicative energy, split forms, or representations on a different carrier. Moving the anchor or Haar word changes neither the coefficient nor the theorem.

## Primary sources

- Adolf Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variablen*, 1898, Göttinger Nachrichten, pp. 309–316, [scan of the reprint](https://www.cs.toronto.edu/~yuvalf/Hurwitz%20Ueber%20die%20Komposition%20der%20Formen.pdf#page=1). Checked the setup of equations (1)–(2) and the matrix reduction: a bilinear product of quadratic forms gives matrix identities after fixing one argument. This does not identify a fixed rational R249 discriminant, and allowed dimension is not sufficient here.
- Christian Bär, *The Faddeev–LeVerrier algorithm and the Pfaffian*, Linear Algebra Appl. 630 (2021), 39–55, [DOI](https://doi.org/10.1016/j.laa.2021.07.023), [author preprint §3.4, Definition 1 and Corollary 1](https://arxiv.org/pdf/2008.04247#page=7). Checked the upper and lower cofactor signs and the identity AK = Pf(A) I. The candidate verifies its six-dimensional instance directly and does not import the paper's algorithm or a real-density argument. No literature novelty is claimed.

## Implementation and build evidence

Six isolated modules in the replay order `NativeRingTactic`, `ThreeSevenNonsquare`, `FiniteCompositionCore`, `SkewSixCertificate`, `SkewObstruction`, `ActualCompositionGram`. The files have no production imports pointing back at them; the validation probe is a scratch module, not a new registered audit. The pinned targeted dependency closure reports 912 jobs, followed by isolated compilation of all six files. Exact commands, tool versions, source hashes and exit statuses are in `build.log` and `axioms.log`; `REPLAY.sh.txt` recreates the checks. The symbolic unfolding of the finite Pfaffian formulas is explicit in the Lean source. Early attempts used a slower normalization or incorrect expansion signs; they are not reported as passing. A direct Core grind proof was rejected because its axiom probe included classical choice, even though its algebraic conclusion was correct. No full Lake build or integration is claimed.

## Result and remaining obligations

The two exact native default-arity obstructions are solved in the isolated candidate. No new required or independent child was found after comparing the existing catalogue: other global composition structures or real scalar extensions are explicitly outside this task, not implicit gaps in these endpoints. Await independent review and integration.

## Integration and paper placement

Keep the native profile P25. A later integrator can place the small certificate helper and five mathematical modules in an isolated native results group, qualify the internal imports, and attach the two native-carrier endpoints, the chart norm, and the discriminant certificates to P25 with host evidence. This is a rational algebraic obstruction on a specified augmentation, not a classification of global Omega response algebras and not a physical assertion.
