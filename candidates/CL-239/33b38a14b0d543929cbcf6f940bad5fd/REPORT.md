# CL-239: adjacent shared readings on the same row at growing arity

## Statement and scope

Claim `33b38a14b0d543929cbcf6f940bad5fd`. Pre-claim main `22840bd5bdbca54e8abbbf4beba272befd5654f8`; isolated claim source `b7850ed07468bdb7c2336ed584409ca6ad961ee7`; Lean 4.35.0. Compare each fixed child node v, its parent u and a fixed outgoing label c on one named completed Ω-energy carrier. At each stage use the **same** shared projection D(v,m) and probe (v,c) for both alternatives. The three ordered widths b≤m≤l grow in the sense that b eventually exceeds each prescribed bound; m then grows as well. If the common preparation sequence converges strongly to x, the parent triple and child triple have projected scalar limits +C(x;v,c) and −C(x;v,c), respectively. The child double-triple has limit +C(x;v,c) on exactly that probe. Here C is the existing signed edge coordinate, not a phase chosen separately for each alternative. The parent minus child triple discrepancy tends to 2C(x;v,c). Requiring this limit to be zero on every fixed edge is equivalent to x=0, so no compatible unit-energy sequence has a strong limit.

## Reuse and dependencies

The exact draft closure appears in `support.tsv`. `Frontier.fixed_root` gives the sign flip on a root's outgoing row using the actual rebased turn. `GlobalConflict.projection/varying/cube_limit/read` pass to the shared projected read with moving strongly convergent inputs. `GlobalConflict.limit/zero_iff/exact_implies/no_unit_limit/doubled_child/total` supply the already-written signed limit, global obstruction, six-turn control and constructive energy identification. The present candidate adds a single bound endpoint for the three signs on the same row, exact convergence of squared half-discrepancies summed over a fixed finite list, and a two-preparation separation theorem. It reuses `Rootless_Global.G406RealFiniteNames` for the established finite-sum convergence rule and `r164EdgeCoord_ext` for completeness of signed edge readings. CL-237 treated a fixed resonant pair and scheduling, not this regime. CL-240 treats escaping preparations and quantifier order, not identification of two strong limits. Searches in the Paper H drafts found the earlier one-edge and limit-then-supremum results; those are not re-proved.

## Derivation and countercheck

Proof authors: ChatGPT and Dot. ChatGPT provided the pinned Paper H draft chain and the argument in `frustration/GlobalConflictDraft.lean` and `GLOBAL.md` at `48d61d2d044844c3ef486887dac4d04d940f2f2e`. Dot authored the exact same-row collection, fixed finite squared-contrast endpoints, two-preparation uniqueness and independent arithmetic control, and ran the isolated replay. No independent review decision is implied.

The limiting upper flip has a different root and leaves the tested child row unchanged. The limiting child flip reverses that row; composing it twice restores its sign. The same shared projection tested against the edge converges to the edge probe itself. Passing via the strong moving-input lemmas preserves both facts. Thus for any fixed finite list the squared half-contrast converges to the sum of the corresponding squared input edge coordinates for three child turns, and to zero for six. With no repeated edges the first quantity has exactly the usual finite energy sampling convention. There is no exchange of a growing list, supremum or norm with the limit. The complete **signed** family of triple discrepancy limits separates strong-limit states even if the preparations use different convergent approximation sequences. No separation follows from the one total or the six-turn scalar read differences.

`control.py` is a separate exact-rational small-plane comparison using orthogonal rotations that tend to the identity and to its negative, a fixed coordinate read and moving inputs. Its finite six-turn differences can remain nonzero although their bounds shrink. It is not a replacement for the Ω maps or an assertion of finite inequality for every actual row.

## Primary sources

I. Halperin, *The Product of Projection Operators*, Acta Sci. Math. (Szeged) 23 (1962), pp. 96–99, [original scan](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf). Checked Theorem 1 on p. 96 and its fixed-product hypotheses: repeated composition of a fixed list of orthogonal projections converges strongly to the projection onto their intersection. Here the width varies, the turns are isometries, and the compared powers are fixed; the one projected read comes after the turn. The original theorem does not prove Ω agreement or justify exchanging the two limits. It is a comparison showing why the present fixed-row sign test is needed.

## Implementation and build evidence

Direct imports: `GlobalConflictDraft` and registered `Rootless_Global.G406RealFiniteNames`. Run with the pinned Lean and Lake on PATH in the isolated claim checkout: `bash <candidate directory>/replay.txt`. It validates support SHA-256, builds the registered dependencies, compiles all unsealed support and the candidate, runs `leanchecker -v SharedRowDiscrepancy`, probes all selected constants including private and generated ones, and executes the rational fixtures. Temporary meta code only probes the environment; it is not a registered module or production import. See `build.log` and `axioms.log` for actual evidence.

## Result and remaining obligations

Resolved at the specified CL-239 scope, awaiting independent review. The criterion requires all fixed rows on the same carrier and a strong preparation limit. It does not exclude weak/escaping unit sequences, finite disagreements under the six-turn control, or other schedules. Finite-probe convergence is not convergence of the entire projected vector in norm or a physical clock. No blocking child is needed for this scope; CL-240 covers the separate finite-versus-global escape question.

## Integration and paper placement

Place under Paper H, frustration: growing views, signed same-row obstruction, six-turn control, then finite discrepancy energy and recovery of strong-limit state. Reuse exactly identical previously registered support by the verified path/digest mapping rather than duplicating it. Any release requires exact registered build/export and independent receipt. The effective objects compared are Ω Responses, not bare-tree path metrics.
