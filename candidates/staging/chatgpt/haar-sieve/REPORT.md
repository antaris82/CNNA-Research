# D1 research review — Haar trace and sieve product

## Statement and scope

For a finite set of distinct arities `q ≥ 2`, multiply the local factor `1 - 1/q` by the normalized native inverse-square Haar trace at depth `N`. The result is `1 - q⁻ᴺ`. Multiplication yields the exact residual product. At `N = k + 2` its defect is nonnegative and at most `2⁻ᵏ`, uniformly in the choice of arities and its cutoff. The induction retains `2⁻ᵏ(1 - 1/Y)` when all chosen arities are at most `Y ≥ 1`. For primes, the result concerns the finite arithmetic sieve product and the relative error for its reciprocal. The cutoff is a natural number. The finite trace identity holds at depths zero and one as well.

## Reuse and dependencies

The sole candidate import is `Phase3_0091.SpectralTrace`. The local bridge uses `p3co_trace_two_closed`, `omegaHaarEnergyRate_weight`, and `r181Arity_difference`. Its remainder uses the existing sector cylinder weight and `TOField` dyadic precision. The selector scans each arity once. `isPrime_eq_true_iff_no_proper_divisor`, the two boundary values, and `primeSieveProduct_step` give the arithmetic interpretation of the prime fold.

## Derivation and countercheck

ChatGPT is the sole proof author of this extension. The source matches the previously drafted `HaarSieveProduct.lean` byte for byte. Existing CNNA declarations retain their original attribution. To pass from local to uniform error, the product defect grows by `Rw` with `0 ≤ R ≤ 1` when a weight `w` is removed. The local upper bound is the scaled difference `2⁻ᵏ(1/(q-1)-1/q)`, which telescopes over all arities, even when some are omitted. `check_sieve.py` uses exact rational arithmetic to check the closed trace and the two bounds for prime, full and odd selections up to cutoff 50 at depths zero through eight. It also checks the full period counts through cutoff seven and the worked example at cutoff five.

## Primary sources

Grob and Schmitt, *Cycles and Patterns in the Sieve of Eratosthenes*, [arXiv:1905.03117](https://arxiv.org/abs/1905.03117), describes the periodic survivor classes. Mertens, [*Ein Beitrag zur analytischen Zahlentheorie*](https://doi.org/10.1515/crll.1874.78.46), and Diamond and Pintz, [Eq. (1.1)](https://www.numdam.org/article/JTNB_2009__21_3_523_0.pdf), concern the product as the prime cutoff varies. The theorem here gives an error in Haar depth for every cutoff. The full-period counting interpretation is an exposition via the Chinese remainder theorem. The Lean claim identifies the finite formal product through its factor and its prime-selector recurrence.

## Implementation and build evidence

`build.log` records the exact native base, Lean version, targeted build of the inherited trace, candidate elaboration with warnings as errors, and a fresh kernel replay. `axioms.log` covers all 25 public declarations of the candidate. Their combined axiom dependencies are `propext` and `Quot.sound`. `finite-checks.log` records the separate arithmetic check. `SHA256SUMS.txt` binds the source, draft and evidence files in this review packet.

A reviewer can check out this review commit and run the following from the repository root with its pinned Lean toolchain.

```sh
packet=candidates/staging/chatgpt/haar-sieve
lake build +Phase3_0091.SpectralTrace
lake env lean --root="$packet" -DwarningAsError=true \
  -o .lake/build/lib/lean/HaarSieveProduct.olean "$packet/HaarSieveProduct.lean"
lake env leanchecker --fresh HaarSieveProduct
python3 "$packet/check_sieve.py"
```

## Result and remaining obligations

The local build and kernel replay support the finite product identity and the uniform relative error theorem. Independent review is pending. The proposed checks are the arithmetic interpretation of the prime fold, the trace and indexing conventions at empty and small cutoffs, the exact use of positivity for the relative defect, and the independence of the modulus from the cutoff. The theorem controls error relative to the reciprocal of the finite sieve product. Prime counting outside full periods is a separate problem.

## Integration and paper placement

The manuscript is an English Paper D1 draft in the shared Paper A and Paper E layout. Its proposed native module placement is alongside `Phase3_0091.SpectralTrace`, subject to independent review and the repository's claim and integration process. The review packet pins the manuscript and proof to a single evidence revision. A canonical sealed attempt can include the TeX source and hash-bind the review PDF, since the candidate manifest accepts textual evidence.
