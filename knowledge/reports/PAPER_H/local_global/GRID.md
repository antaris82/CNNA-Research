# The integer grid in the native rational field

[Native Lean draft](GridDraft.lean) · namespace `LocalStar.Rootless.StrideGrid`

Let $[a]$ denote the project’s cast of a path count $a$ into `QStar`. The predicate `Integral x` means that $x=[a]-[b]$ for two path counts. All arithmetic here lives in the native rational field. This predicate imposes no condition on the time parameter or on general completed energies.

| Public declarations in `LocalStar.Rootless.StrideGrid` | Established property |
| --- | --- |
| `int_nat`, `int_zero`, `int_one` | The grid contains every path count, including zero and one. |
| `int_neg`, `int_add`, `int_mul` | The grid is closed under negation, addition and multiplication. |
| `den` | Every rational $x$ admits a strictly positive path count $d$ with $[d]x$ in the grid. |
| `asNat` | For every strictly positive grid element $x$ there exists a strictly positive path count $d$ with $[d]=x$. |

**Why the descent is legitimate.** `LocalStar.Rootless.StrideGrid.den` uses `TreeQ.exists_ofF` inside a proposition. Multiplication by the given denominator equals the embedding of the numerator by the quotient cross-product criterion `TreeQ.ofF_sound`. The numerator splits into its positive and negative path counts by `TreeZ.mkZ_self` and `TreeZ.mkZ_eq_sub`. The witness need not be a reduced denominator. No canonical fraction representative is selected.

Conversely, `LocalStar.Rootless.StrideGrid.asNat` reflects the inequality $[b]\le[a]$ to path order by `TreeQ.pathLE_of_natCast_le`. The witness is `TreeN.diff b a`. Its positivity follows from the strict input inequality. This permits induction on path counts when a separate argument constructs a smaller positive grid element. Neither a recurrence nor the impossibility of a zero coefficient is asserted by these arithmetic lemmas alone.

The sole direct import is `TreeAnalysis.RationalOrder`. The file compiled with Lean 4.35.0 using one thread and passed targeted replay with `leanchecker -v GridDraft`. The separate `#print axioms` audit of all eight public theorems reported only `Quot.sound`.
