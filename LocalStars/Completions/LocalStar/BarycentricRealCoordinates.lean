module

public import LocalStar.BarycentricMetric

@[expose] public section

/-!
# Task 31 — finitely supported barycentric points with real (`TreeR QStar`) coefficients

A separate carrier, NOT identified with the metric completion.  Scalars: the existing real carrier
`TreeR QStar` (its order `≤` is the Foundation order `RLe`).  No second real field is introduced.

* (since Task 32C the finite real sums `sumRL`, `sumRL_congr`, `sumRL_ofQ` and the real absolute value
  `absR`, `absSeq`, `abs_abs_sub_le`, `absR_ofQ` are defined, unchanged, in the lower module
  `LocalStar.BarycentricMetric`, so that the independent real-flow module can use them);
* `BaryPtR b` — finitely supported real barycentric points: coefficient function, explicit support
  witness, vanishing off the witness, nonnegative coefficients, total `𝟙` (all scalar-support
  conditions are fields of the structure, hence visible in every statement about it);
  `BaryPtR.Eqv` — equality of coefficient functions (witnesses ignored);
* `toReal` — the coefficient embedding of rational barycentric points (R1, `toReal_coef`);
  `toReal_eqv_iff` (R2: compatibility with extensional equality, both directions);
  `toReal_mix_coef` (R3: convex combinations are preserved coefficientwise);
* `realizeR` — the real edge-coordinate realization; `realizeR_toReal` (R4);
  `realizeR_vanish` — a finite real point vanishes on every edge outside the root paths of its
  support (finite realization support);
* `realDist` — the real `L¹` edge-coordinate distance; `realDist_toReal` (R5: equals
  `ofQ (bdist p q)` on rational points).

Not proved here: the metric laws of `realDist` on arbitrary real points.  (Task 32C proves the
symmetry `realDist_symm`, rational density `baryPtR_rat_dense` in
`LocalStar.BarycentricRealTruncation`, and the embedding into the completion under an explicit
choice hypothesis, `embedR_of_choice`, or with supplied tracked approximations, `embedR_of_tracked`,
in `LocalStar.BarycentricFlowCauchy`.)
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE succ maxN)

namespace LocalStar

namespace SComplex

open FTree Energy

variable {b : TreeN}


/-! ## Real barycentric points -/

/-- **Finitely supported real barycentric points**: coefficients in `TreeR QStar` with an explicit
finite support witness, nonnegative, of total `𝟙`. -/
structure BaryPtR (b : TreeN) where
  coef : Word (Child b) → TreeR QStar
  supp : List (Word (Child b))
  vanish : ∀ v, ¬ InL v supp → coef v = 𝟘
  nonneg : ∀ v, 𝟘 ≤ coef v
  total_one : sumRL (dedupL supp) coef = 𝟙

/-- Extensional equality of real barycentric points (support witnesses ignored). -/
def BaryPtR.Eqv (p q : BaryPtR b) : Prop := ∀ v, p.coef v = q.coef v

/-- **The coefficient embedding** of rational barycentric points. -/
def toReal (p : BaryPt b) : BaryPtR b where
  coef := fun v => TreeR.ofQ (p.coef.fn v)
  supp := p.coef.supp
  vanish := fun v hv => by rw [p.coef.vanish v hv]; rfl
  nonneg := fun v => TreeR.ofQ_le_ofQ (p.nonneg v)
  total_one := by
    rw [sumRL_ofQ]
    exact congrArg TreeR.ofQ p.total_one

/-- **R1.** -/
theorem toReal_coef (p : BaryPt b) (v : Word (Child b)) :
    (toReal p).coef v = TreeR.ofQ (p.coef.fn v) := rfl

/-- **R2.** The embedding respects and reflects extensional equality. -/
theorem toReal_eqv_iff (p q : BaryPt b) : BaryPtR.Eqv (toReal p) (toReal q) ↔ BaryPt.Eqv p q :=
  ⟨fun h v => TreeR.ofQ_injective (h v), fun h v => by rw [toReal_coef, toReal_coef, h v]⟩

/-- **R3.** Convex combinations are preserved coefficientwise. -/
theorem toReal_mix_coef (p q : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) (v : Word (Child b)) :
    (toReal (mixPt p q t h0 h1)).coef v =
      (𝟙 + -TreeR.ofQ t) * (toReal p).coef v + TreeR.ofQ t * (toReal q).coef v := by
  rw [toReal_coef, mixPt_coef, TreeR.ofQ_add, TreeR.ofQ_mul, TreeR.ofQ_mul, TreeR.ofQ_add,
    TreeR.ofQ_neg, TreeR.ofQ_one]
  rfl

/-- **The real edge-coordinate realization.** -/
def realizeR (p : BaryPtR b) (e : Word (Child b)) : TreeR QStar :=
  sumRL (dedupL p.supp) (fun v => p.coef v * TreeR.ofQ (ecoord v e))

/-- **R4.** The real realization of an embedded rational point is the embedded rational
realization. -/
theorem realizeR_toReal (p : BaryPt b) (e : Word (Child b)) :
    realizeR (toReal p) e = TreeR.ofQ (realize p e) := by
  unfold realizeR realize wsum
  rw [← sumRL_ofQ]
  exact sumRL_congr _ fun v _ => (TreeR.ofQ_mul _ _).symm

/-- **Finite realization support**: a real barycentric point vanishes on every edge that is not on
the root path of a support vertex. -/
theorem realizeR_vanish (p : BaryPtR b) {e : Word (Child b)} (he : ¬ InL e (bindL sufs p.supp)) :
    realizeR p e = 𝟘 := by
  unfold realizeR
  have h : ∀ l : List (Word (Child b)), (∀ v, InL v l → InL v p.supp) →
      sumRL l (fun v => p.coef v * TreeR.ofQ (ecoord v e)) = 𝟘 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v l ih =>
      intro hl
      show p.coef v * TreeR.ofQ (ecoord v e) + sumRL l _ = 𝟘
      rw [ih (fun w hw => hl w (Or.inr hw)), ecoord_not_mem (fun h' => he
        ((inL_bindL_iff sufs _ e).mpr ⟨v, hl v (Or.inl rfl), h'⟩))]
      show p.coef v * TreeR.ofQ 𝟘 + 𝟘 = 𝟘
      rw [← TreeR.zero_def, mul_zero, add_zero]
  exact h _ fun v hv => (mem_dedupL _ v).mp hv

/-- The canonical common edge carrier of two real points. -/
def realCarrier (p q : BaryPtR b) : List (Word (Child b)) :=
  Green.nubL (appL (bindL sufs p.supp) (bindL sufs q.supp))

/-- **The real `L¹` edge-coordinate distance** of two finitely supported real barycentric points. -/
def realDist (p q : BaryPtR b) : TreeR QStar :=
  sumRL (realCarrier p q) (fun e => absR (realizeR p e + -realizeR q e))

/-- **R5. Compatibility with the rational metric.** -/
theorem realDist_toReal (p q : BaryPt b) :
    realDist (toReal p) (toReal q) = TreeR.ofQ (bdist p q) := by
  have hl : NodupL (realCarrier (toReal p) (toReal q)) := Green.nodup_nubL _
  rw [bdist_witness p q hl
      (fun e he => (realizePot p).vanish e fun h => he ((Green.mem_nubL e _).mpr (inL_appL_left _ h)))
      (fun e he => (realizePot q).vanish e fun h => he ((Green.mem_nubL e _).mpr (inL_appL_right _ h))),
    ← sumRL_ofQ]
  refine sumRL_congr _ fun e _ => ?_
  rw [realizeR_toReal, realizeR_toReal, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, absR_ofQ]

end SComplex

end LocalStar

end
