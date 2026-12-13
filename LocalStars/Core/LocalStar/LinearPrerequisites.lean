module

public import DimensionFoundation.ProjectionLaws

@[expose] public section

/-!
# Task 16 — Part VI. Scalar, projection, basis and permutation prerequisites of `L ⊕ T`

Reuses the Foundation child-coordinate module `ChildModule.F K b = Child b → K` over an arbitrary
`TField K`, with `projL x = (inv (natCast b) · Σ_i x i) · u_b` and `projS x = x − projL x`.

**L01 — scalar assumptions.**  The only division in the projection formula is by `natCast b`.
Within the `TField` interface this divisor is nonzero **iff** the arity is positive
(`natCast_ne_zero_iff`); the nonvanishing is a consequence of the interface law `charZero`, not an
extra hypothesis.  The Foundation's positivity hypothesis `PathLT zero b` is **not needed** for
the transverse property of `projS`, for the uniqueness of the decomposition and for `L ∩ T = 0`:
at arity zero the coordinate space is a point (`arity_zero_point`), and the statements hold
without the hypothesis (`projS_inS_all`, `decomposition_unique_all`, `inL_inS_zero_all`).  The
original Foundation theorems are unchanged; these are separate, weaker-hypothesis theorems.

**L02 — equivariance.**  For every child permutation (an explicit inverse pair `σ, τ`) the
longitudinal projection is invariant and equivariant (`projL_perm`, `projL_perm_invariant`), the
transverse projection is equivariant (`projS_perm`); the subspaces are preserved (Foundation
`inL_perm`, `inS_perm`) and the coordinate pairing is invariant (Foundation `dot_perm`).

**Basis versus subspace.**  The transverse *subspace* is permutation-invariant, but the labelled
transverse basis `tv j = e_{j+1} − e_0` is **not**: any relabelling moving the child `0` to a
nonzero child sends a basis vector outside the basis family (`tv_not_perm_stable`).  So a basis
of `T` (and its orientation) is additional labelled data, while `T` itself is canonical relative
to the symmetric coordinate structure.
-/

open CSR CRing TField FinSum ChildModule

namespace LocalStar
namespace LinPre

variable {K : Type} [TField K]

/-! ## L01: the scalar divisor -/

/-- **The divisor of `projL` is nonzero iff the arity is positive** (any `TField`). -/
theorem natCast_ne_zero_iff (b : TreeN) : natCast (K := K) b ≠ 𝟘 ↔ TreeN.PathLT TreeN.zero b := by
  constructor
  · intro h
    cases b with
    | nil => exact absurd rfl h
    | cons c b => exact TreeN.PathLT.zero_lt c b
  · exact natCast_ne_zero_of_pos

omit [TField K] in
/-- At arity zero the coordinate space is a point. -/
theorem arity_zero_point (x y : F K TreeN.zero) : x = y :=
  funext fun i => (Child.zero_empty i).elim

/-- `projS` lands in `T` for **every** arity (no positivity hypothesis). -/
theorem projS_inS_all {b : TreeN} (x : F K b) : InS (projS x) := by
  cases b with
  | nil => rfl
  | cons c bp => exact projS_inS (TreeN.PathLT.zero_lt c bp) x

/-- Uniqueness of the decomposition for **every** arity. -/
theorem decomposition_unique_all {b : TreeN} {l s l' s' : F K b}
    (hl : InL l) (hs : InS s) (hl' : InL l') (hs' : InS s')
    (h : addV l s = addV l' s') : l = l' ∧ s = s' := by
  cases b with
  | nil => exact ⟨arity_zero_point l l', arity_zero_point s s'⟩
  | cons c bp => exact decomposition_unique (TreeN.PathLT.zero_lt c bp) hl hs hl' hs' h

/-- `L ∩ T = 0` for **every** arity. -/
theorem inL_inS_zero_all {b : TreeN} {x : F K b} (hl : InL x) (hs : InS x) : x = zeroV := by
  cases b with
  | nil => exact arity_zero_point x zeroV
  | cons c bp => exact inL_inS_zero (TreeN.PathLT.zero_lt c bp) hl hs

/-! ## L02: permutation equivariance -/

section Perm

variable {b : TreeN} (σ τ : Child b → Child b) (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i)

include h1 h2 in
/-- The longitudinal projection is invariant under child permutations. -/
theorem projL_perm_invariant (x : F K b) : projL (fun i => x (σ i)) = projL x := by
  funext i
  show inv (natCast b) * sumC b (fun i => x (σ i)) * 𝟙 = inv (natCast b) * sumC b x * 𝟙
  rw [sumC_perm σ τ h1 h2 x]

include h1 h2 in
/-- **Equivariance of `projL`.** -/
theorem projL_perm (x : F K b) : projL (fun i => x (σ i)) = fun i => projL x (σ i) := by
  rw [projL_perm_invariant σ τ h1 h2 x]
  rfl

include h1 h2 in
/-- **Equivariance of `projS`.** -/
theorem projS_perm (x : F K b) : projS (fun i => x (σ i)) = fun i => projS x (σ i) := by
  funext i
  show x (σ i) + -projL (fun i => x (σ i)) i = x (σ i) + -projL x (σ i)
  rw [projL_perm σ τ h1 h2 x]

end Perm

/-! ## The labelled transverse basis is not permutation-stable -/

theorem one_ne_neg_one : (𝟙 : K) ≠ -𝟙 := fun h => by
  have e : (𝟙 : K) + 𝟙 = -𝟙 + 𝟙 := congrArg (fun t => t + 𝟙) h
  rw [neg_add_cancel] at e
  apply natCast_succ_ne_zero (K := K) TreeN.one
  show 𝟙 + (𝟙 + 𝟘) = 𝟘
  rw [add_zero]
  exact e

/-- **Basis noncanonicity**: a relabelling `σ` sending the child `0` to the nonzero child `j₀ + 1`
sends the basis vector `tv j₀` outside the family `{tv j}`. -/
theorem tv_not_perm_stable {c : UnitChild} {bp : TreeN} (σ : Child (c :: bp) → Child (c :: bp))
    (j₀ : Child bp) (hσ : σ (Child.zeroC c bp) = Child.shift c j₀) (j : Child bp) :
    (fun i => tv (K := K) c bp j₀ (σ i)) ≠ tv c bp j := fun e => by
  have e0 := congrFun e (Child.zeroC c bp)
  have l : tv (K := K) c bp j₀ (σ (Child.zeroC c bp)) = 𝟙 := by
    rw [hσ, tv_at_shift, delta_self]
  rw [l, tv_at_zero] at e0
  exact one_ne_neg_one e0

end LinPre
end LocalStar
end
