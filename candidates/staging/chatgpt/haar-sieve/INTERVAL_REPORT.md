# Paper D1 interval extension

## Statements and scope

Let `Phi(X,y)` count the positive integers up to the nonnegative rational `X` that have no prime divisor at most the native cutoff `y`. Let `rho(y)` be the sieve product from CL-372 and write `R(X,y) = Phi(X,y) - X rho(y)`. The interval extension proves the following statements in Lean.

| Statement | Declaration |
| --- | --- |
| The computed floor has lower bound `floor(X) <= X` and strict upper bound `X < floor(X)+1` | `floorQ_spec` |
| A survivor has no divisor selected by the native prime test | `sieveAdmits_spec` |
| A prime step removes exactly the previous survivors up to `X/p` | `survivorCount_step` |
| The initial discrepancy is `floor(X)-X`, in `(-1,0]` | `intervalRemainder_one`, `intervalRemainder_one_bounds` |
| At a prime cutoff `p`, the discrepancy is `R(X,p-1)-R(X/p,p-1)` | `intervalRemainder_step` |
| At a composite cutoff the discrepancy is preserved | `intervalRemainder_step_of_not_prime` |
| For `N = k+3`, `0 <= R(X,y) - (Phi(X,y)-X/H_N(y)) <= X rho(y) 2^(-k)` | `intervalRemainder_haar_bound` |

## Derivation and boundaries

The floor is a bounded search on `TreeN` using the existing computable Archimedean bound of `QStar`. The count enumerates `1` through the resulting floor and tests divisibility with `RatNF.quotN` and the existing exact-divisor specification. The existing native theorem `r250_bezout_nat` supplies a signed witness for distinct primes. The positive component of the resulting integer witness proves cancellation of a different prime in `DvdN` on `TreeN`. The bounded count of multiples is matched to the count on the quotient interval by a separate floor and counting proof.

The Haar comparison uses `primeTraceProduct_relative_error` from the exact reviewed CL-372 source. At depth at least three, its defect `D` satisfies `0 <= D <= 1/2`. The mean-count change is `X rho(y) D/(1-D)`, and its upper bound allows the same depth offset for every sieve cutoff. The size of `X` still scales the absolute estimate. The arithmetic remainder, the square-cutoff explanation in the paper, and the classical prime-counting error have different scopes. This extension gives the exact recurrence for the arithmetic remainder. The square-cutoff formula is supplied as mathematical context in D1. A cancellation estimate at the scale of the prime-counting error remains outside these Lean declarations.

The example at cutoff 5 addresses Bernhard's partial period count. With endpoints 100 and 101, the counts are 26 and 27, and the discrepancies are -2/3 and +1/15. The second endpoint disproves rounding down the mean. The discussion of those finite remainders is distinct from the question about the logarithmic integral in [Bernhard's post 72](https://www.astronews.com/community/threads/sieb-des-eratosthenes.11067/post-157244).

## Evidence and reproduction

The proof is ChatGPT-authored. The extension adds `HaarSieveInterval.lean` to the review branch. `HaarSieveProduct.lean` is byte-identical to the independently reviewed revision `c27f6850`. These files are staged for review. The previous independent reviews apply to the CL-372 source.

`interval-build.log` records targeted elaboration and both the ordinary and fresh kernel replays. `interval-axioms.log` covers all 12 new public declarations. Their combined axiom dependencies are `propext` and `Quot.sound`. `interval-controls.lean.txt` gives eight finite Lean checks, including noninteger and empty endpoints and positive and negative remainders. `check_interval.py` is an exact rational comparison with a separate greatest-common-divisor formulation of the count. Its result is in `interval-exact-controls.log`.

From the repository root at the exact review revision, run:

```sh
packet=candidates/staging/chatgpt/haar-sieve
lake build +Phase3_0091.SpectralTrace +LocalStar.NormalFormCompatibility \
  +RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Bezout
for module in HaarSieveProduct HaarSieveInterval; do
  lake env lean --root="$packet" -DwarningAsError=true \
    -o ".lake/build/lib/lean/$module.olean" "$packet/$module.lean"
done
lake env leanchecker --fresh HaarSieveInterval
lake env lean -DwarningAsError=true --stdin < "$packet/interval-controls.lean.txt"
python3 "$packet/check_interval.py"
```
