# CL-105: constructive label decoding and the full-ledger obstruction

## Statement and scope

Reopened attempt for Paper E / EW-RG7. Exact source
`847f796df3aa29865c5fb5378662a5259e943c5e`, claim
`e857e0ff1e844777a4b49880232c1709`, Lean 4.35.0.

1. For an abstract finite weight list with supplied Cauchy representatives
   and a positive rational lower bound on the total, a finite rational
   scan returns a Type-valued label with positively separated weight.
   If labels are duplicate-free and products of distinct weights are zero,
   that label carries the whole total; for a normalized list its weight is one.
   The Prop-only witness from positive total needs no supplied rational budget.
2. **The abstract singleton hypotheses cannot be realized on the full
   CL-103 sibling ledger with positive total.** For every state of the
   actual energy completion, pairwise-zero products of distinct weights
   hold if and only if all the weights are zero. More directly, if all
   weights other than any chosen one vanish, the chosen one also vanishes.
3. On the actual ledger one can instead decode the predominant label of
   a *promised* sibling column. For arity $p\ge3$ the strict half-threshold
   radius is $(p-2)/(2p)$, sharp for this scan. At $p=2$ distinct columns
   are exactly indistinguishable by these weights.

## Reuse and dependencies

The earlier sealed CL-105 attempt
`540ab5adea6240eba6ebeb6bc553617a` remains immutable. Its generic
`C105Scan`, `C105Budget` and actual predominant-column `C105Deficit`
sources are reused byte-for-byte. The independent review
`5156f8af68e643d7a09a2a46157ea026` checked those parts and rejected
`c105ActualSingleton` as vacuous. This attempt does not import or resubmit
that declaration. `C105Obstruction` proves the obstruction natively.

Reuse the sealed CL-103 chain `f9f551556c074550971b4c2fa14e514d`,
especially `c103_full_collective_zero` and the definition of `c103Weight`.
These are candidate dependencies, not asserted to be production imports.
Native support comes from `p3b_finite_linear_sum_pair`, `sumRL_sub_carrier`,
`TreeR.eq_zero_of_mul_eq_zero_of_apart` and `TreeR.eq_of_not_apart`.
No need for choice to obtain representatives or decide an arbitrary
constructive real zero. The open logical decision problem without a
guarantee remains CL-101; this is not a duplicate obligation.

## Derivation and countercheck

On an abstract length-$N$ list, choose a dyadic error $\varepsilon$
with $3N\varepsilon<B$. A read above $2\varepsilon$ certifies
$w_j>\varepsilon$. If none exists, the total is at most
$3N\varepsilon<B$. For pairwise-zero products, apartness cancellation
forces every other weight to zero. This argument does not assert that
the actual sibling ledger has exclusive support.

For actual state $x$ and child $i$, let $b_i$ be the signed pairing with
its sibling column. Pairing $x$ with the zero collective chart proves
$\sum_i b_i=0$. Each weight is a fixed positive scalar times $b_i^2$,
so weight zero is equivalent to pairing zero. If all other weights
vanish, the sum identity gives $b_j=0$. Under pairwise-zero products,
assuming any weight apart from zero forces every other weight zero,
then forces that weight zero too. Tightness of apartness establishes
each equality constructively. In particular a positive rational budget
and the pairwise-product hypothesis imply False.

For the independent column-decoding claim, the true selected weight is
$(p-1)/p$, and each other weight is $1/(p(p-1))$. They lie on opposite
sides of $1/2$ at $p\ge3$. At the allowed-error boundary, pushing the
selected weight down to $1/2$ while leaving the others unchanged makes
the strict scan fail. At $p=2$ both distinct columns read $(1/2,1/2)$.
A predominant column is not an exclusive event.

Exact Python fraction controls: 4,800 budget scans, 8,255 column cases
including boundary failures, and 3,276 centered read vectors
for $p=2,\ldots,7$. These are arithmetic crosschecks, not a time-evolution
model or evidence of event formation.

## Primary sources

Errett Bishop and Douglas Bridges, [*Constructive Analysis* (1985)](https://link.springer.com/book/10.1007/978-3-642-61667-9),
publisher record for constructive reals and error control. Douglas Bridges
and Fred Richman, [*Varieties of Constructive Mathematics* (1987), publisher
excerpt p. 4](https://assets.cambridge.org/97805213/18020/excerpt/9780521318020_excerpt.pdf#page=4),
context for the distinction between omniscience and constructive decisions.
These references were verified in the prior attempt. Neither supplies or
is a premise of the Ω pairing obstruction.

## Implementation and build evidence

Run `bash replay.txt <scratch-candidate-directory> <source-checkout>`.
The script verifies the exact source SHA, hashes every sealed CL-103 file
and the three reused CL-105 modules, builds the seven registered native
dependency targets (1,108 jobs), compiles the three CL-103 and four
CL-105 modules into a fresh output directory, and matches all 57
declaration audits against the actual source names. Lean 4.35.0 commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Build and axiom checks pass
with only `propext` / `Quot.sound` and no proof escapes or Mathlib. Raw
axiom results and build diagnostics are attached; no full production build
or independent review of the corrected dossier is claimed.

## Result and remaining obligations

Generic constructive label extraction and the actual predominant-column
decoder stand. Exact single-supported positive weight on the full actual
CL-103 ledger is refuted, not merely assumed as a premise of a decoder.
There is no new required linked obligation. Independent review of the
corrected proof and later integration remain pending.

## Integration and paper placement

Register only after independent verification. Put generic finite scanning
with constructive weight utilities and the full-ledger theorem downstream
of the native CL-103 pairing results. Keep the negative actual theorem and
positive conditional predominant-decoding result distinct in Paper E.
No event law, frequency law or exclusive detector record is inferred.
