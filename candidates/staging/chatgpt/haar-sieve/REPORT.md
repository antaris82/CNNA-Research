# CL-372 — D1 review revision with a native prime selector

## Statement and scope

For a finite set of distinct arities `q ≥ 2`, multiply the local factor `1 - 1/q` by the normalized native inverse-square Haar trace at depth `N`. The result is `1 - q⁻ᴺ`. Multiplication yields the exact residual product. At `N = k + 2` its defect is nonnegative and at most `2⁻ᵏ`, uniformly in the chosen arities and in the cutoff. The stronger bound `2⁻ᵏ(1 - 1/Y)` holds for `Y ≥ 1` when all chosen arities are at most `Y`. Both bounds have public declarations for the prime specialization. Its cutoff and divisor scan are on `TreeN`. The finite trace identity holds at depths zero and one as well.

## Reuse and dependencies

The candidate imports `Phase3_0091.SpectralTrace` and `LocalStar.NormalFormCompatibility`. It uses `p3co_trace_two_closed`, `omegaHaarEnergyRate_weight`, `omegaSectorCylinderWeight_step` and `TOField.epsIndex` for the trace results. `RatNF.quotN` and `RatNF.quotN_mul_of_dvd` supply the exact native divisor test for positive `d`. The reverse direction is the witness `quotN n d` for `RatNF.DvdN d n`. Bounded structural recursion then checks the divisors `2 ≤ d < n`. `isPrime_eq_true_iff_no_proper_divisor` proves the selector specification. The prime product uses `TreeN.pred` for its cutoff. `primeSieveProduct_step` proves the multiplication rule and the zero and one cutoff theorems identify the empty product.

## Derivation and countercheck

ChatGPT authored the revised Lean module. Dot independently reviewed [the previous exact revision](https://github.com/antaris82/CNNA-Research/commit/6c7f836a7d6c48618c7b7a496880701305c6520a), identified the `Nat` adapter and pointed to the existing native quotient and divisibility declarations in [issue #76](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8151556119). The revised Lean code reuses those declarations and contains new proofs of the bounded scan invariant and of the prime cutoff specialization. The trace and error proofs from the previous revision are preserved. A public wrapper exposes the existing finite-cutoff bound, and the prime wrapper applies `TreeN.succ_pred` at a positive cutoff. Dot's reported 36,855 exact rational checks and 10 period checks belong to the previous revision. The present author checks are recorded independently of those results.

## Primary sources

Grob and Schmitt, [*Cycles and Patterns in the Sieve of Eratosthenes*](https://arxiv.org/abs/1905.03117), describes the periodic survivor classes. Mertens, [*Ein Beitrag zur analytischen Zahlentheorie*](https://doi.org/10.1515/crll.1874.78.46), and Diamond and Pintz, [Eq. (1.1)](https://www.numdam.org/article/JTNB_2009__21_3_523_0.pdf), concern the product as the prime cutoff varies. The theorem here gives an error in Haar depth for every cutoff. The full-period counting interpretation is an exposition via the Chinese remainder theorem. The Lean claim identifies the finite formal product through its factor and its prime-selector recurrence.

## Implementation and build evidence

`build.log` records the actual source base, Lean version, targeted dependency builds, candidate elaboration with warnings as errors, and a fresh kernel replay. `axioms.log` covers all 26 public declarations of the candidate. Their combined axiom dependencies are `propext` and `Quot.sound`. `finite-checks.log` records the kernel-checked native selector cases from 0 through 15, with 25 and 29 as additional cases, the empty cutoff products and the depth-2 product at cutoff 2. It also records the exact rational control in `check_sieve.py` over 51 cutoffs, nine depths and three selections, including full periods through cutoff seven. `SHA256SUMS.txt` binds the source, draft and evidence files in this review packet.

The review commit descends from the previous packet. The author's build used canonical source base `a64e6a6c2bbd5fdde58610771f259590dca01852`. The native sources, Lake inputs and toolchain are byte-identical to those at the previous review base `33ab70a830da518c7185a4c0924a8dfbfa3b7dc9`. A reviewer can check out the revised review commit and run:

```sh
packet=candidates/staging/chatgpt/haar-sieve
lake build +Phase3_0091.SpectralTrace +LocalStar.NormalFormCompatibility
lake env lean --root="$packet" -DwarningAsError=true \
  -o .lake/build/lib/lean/HaarSieveProduct.olean "$packet/HaarSieveProduct.lean"
lake env leanchecker --fresh HaarSieveProduct
lake env lean --stdin < "$packet/native-controls.lean.txt"
python3 "$packet/check_sieve.py"
```

## Result and remaining obligations

The requested native selector and cutoff are implemented and have passed the author's local checks. Independent verification applies to this exact revision. The review should check the range of the bounded scan, the positive-divisor premise, the cutoff transition, and both relative bounds against the paper. Counting integers outside full periods is a separate problem.

## Integration and paper placement

The English Paper D1 revision retains the shared Paper A and Paper E layout and explains the native divisor test and finite-cutoff endpoint. The immutable review lineage preserves the previous packet. This revision is evidence for CL-372. The canonical claim and integration process remains separate.
