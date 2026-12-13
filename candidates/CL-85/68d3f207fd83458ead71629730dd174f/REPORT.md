## Statement and scope

CL-85 (P97), claim base `cde41ce7178fc4c6f0a316f26a6277a677443650`. The real linear span of the actual longitudinal five-vertex response Lie carrier is the real skew, row-zero $5\times5$ matrix algebra. Its restriction to the sum-zero subspace with the counting inner product is Lie-isomorphic to Mathlib's definite $\mathfrak{so}(4)$ over $\mathbb R$. The native rational carrier injects into this real form and maps commutators exactly; its image as a set is not asserted to exhaust arbitrary real matrices.

## Reuse and dependencies

The native objects are `LocalStar.PL ie.b23aj2SkewGauge` (namespace spelled `PLie`), `b23aj20LongFam`, `b23aj20_lieGen_iff_skewGauge`, `LocalStar.opMul`, `LocalStar.comm` and `LocalStar.Rootless.r160StageReflection_square`. The comparison uses the existing finite-index encode/decode and the rational evaluation and input maps in the separate bridge. It uses Mathlib's existing `LieAlgebra.Orthogonal.so`, not a separate competing four-dimensional Lie structure. No new native source or registered module.

## Derivation and countercheck

Place the center at coordinate 0 and retain all four native leaf labels. The counting-metric chart $U$ is the normalized real contrast matrix with column norm squares $2,6,12,20$. Lean computes $U^\mathsf{T}U=I_4$ and $UU^\mathsf{T}=P:=I_5-\mathbf1\mathbf1^\mathsf{T}/5$. Its range is precisely the sum-zero condition and it preserves the counting dot product. For skew $A$, row-zero gives $AP=PA=A$. Hence restriction $A\mapsto U^\mathsf{T}AU$ and extension by zero $X\mapsto UXU^\mathsf{T}$ are mutual inverses and the former preserves commutators. This is a Lie equivalence, not merely a dimension match.

The native-to-real map preserves the finite sum defining operator multiplication and reflects the skew and zero-row constraints. Scalar extension is verified separately: applying $A\mapsto P(A-A^\mathsf{T})P$ to rational matrix units yields images of actual native gauge matrices. Those images span the real gauge carrier because this projection without its factor $1/2$ doubles every matrix in that carrier. The existing longitudinal generation theorem then identifies the real span of the actual generated carrier.

For the detector-independent stage law, the square of the existing stage reflection evaluates to its own stage unit. This is never $I_5$; if a leaf is inactive the stage unit also differs from the full sum-zero projection $P$, since its inactive diagonal entry is zero whereas $P$ has diagonal entry $4/5$. This does not claim the global response algebra is $\mathfrak{so}(4)$.

## Primary sources

H. Weyl, [*The Classical Groups: Their Invariants and Representations*](https://press.princeton.edu/books/paperback/9780691057569/the-classical-groups), original 1939; bibliographic record and discussion of orthogonal groups checked. For the exact formal target, [pinned Mathlib `Algebra/Lie/Classical.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Lie/Classical.lean), Orthogonal section, defines the skew-adjoint Lie subalgebra for the identity form. The result here binds that classical construction to the actual native finite response and its stage distinction. No novelty is claimed for abstract orthogonal Lie theory or the contrast matrix.

## Implementation and build evidence

Lean 4.35.0, Mathlib v4.35.0 pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`; all registered build requests were targeted. Native target build: 231 jobs. Comparison requests: `Bridge.FiniteIndexPort`, `Bridge.NumberEvaluation`, and `Bridge.RealEvaluation`, dependency/cache counts in raw logs. `build.log` records isolated builds in order: `SkewGaugeHelmert`, `SkewGaugeNativePort`, `SkewGaugeRealSpan`; scratch candidate object directory added to `LEAN_PATH`. The replay probe imports those three and issues the commands in `axioms.log`: 55 public declarations, no axioms beyond propext, Classical.choice and Quot.sound. No full build or upstream change.

## Result and remaining obligations

Requested bracket-preserving comparison, real span and stage distinction are proved on the exact finite carrier. No new follow-up proof obligation found within this scope. Independent review and comparison-layer integration remain pending.

## Integration and paper placement

Part D1, P97. Place the comparison in the existing separate Mathlib bridge; integrate after independent review, keeping the native sources and their assumptions distinct. Do not infer a full-$\Omega$ or physical spacetime statement.
