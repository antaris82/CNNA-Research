import Kinematics.CompatibilityImports
import Kinematics.Task10Causal
import Kinematics.Task10Hyperbolic

/-!
# Task 29 — probe 1: what the chronological order does *not* determine (issues A and B)

Two audit questions of Task 29 are decided here by explicit witnesses inside the existing
intrinsic definitions.  Nothing is redefined: `Task9.NS`, `Task9.BS`, `Task9.ConeS`,
`Task10.CLt` are used exactly as they stand.

**Issue B (scale).**  For every `l > 0` the dilation `x ↦ l • x` is an automorphism of the
intrinsic chronological relation `≺ₛ` in both directions (`Task29.dil_CLt_iff`), while it
multiplies the intrinsic bilinear form by `l²` (`Task29.BS_dil`).  Consequently the
chronological order alone cannot determine the quadratic/bilinear form, nor any
normalization ("scale"): the concrete witness `l = 2` gives an order automorphism with
`BS (2•1) (2•1) = 4 ≠ 1 = BS 1 1` (`Task29.order_does_not_determine_the_form`).  The most
that could possibly be recovered from the order is the form up to a positive factor.

**Issue A (what is primitive).**  The square cone `Task9.ConeS = {x ∘ x}` is *defined* from
the Jordan product, hence carried by the carrier datum; but it is **not** determined by the
pair (linear carrier, `N_𝒮`): the linear involution `x ↦ -x` preserves `N_𝒮` exactly and
maps the cone onto the opposite cone (`Task29.cone_not_determined_by_norm`).  So "the cone
is derived" (Task 9, from the Jordan product) and "the cone is an independent input"
(Task 28, relative to `(𝒮 as a vector space, N_𝒮)`) are statements at two different levels,
and both are correct at their own level.
-/

noncomputable section

namespace Task29

open Task9 Task10

/-! ## Dilations -/

/-- Homogeneity of the intrinsic quadratic form. -/
theorem NS_smul (l : ℝ) (x : Spin) : NS (l • x) = l ^ 2 * NS x := by
  show (l * x.1) ^ 2 - sip (l • x.2) (l • x.2) = l ^ 2 * (x.1 ^ 2 - sip x.2 x.2)
  rw [sip_smul_self]; ring

/-- Homogeneity of the intrinsic bilinear form. -/
theorem BS_dil (l : ℝ) (x y : Spin) : BS (l • x) (l • y) = l ^ 2 * BS x y := by
  rw [BS_smul_left, BS_smul_right]; ring

/-- **Issue B (central).**  Every positive dilation is an automorphism of the intrinsic
chronological relation, in both directions. -/
theorem dil_CLt_iff {l : ℝ} (hl : 0 < l) (x y : Spin) : CLt x y ↔ CLt (l • x) (l • y) := by
  constructor
  · intro h
    have : l • y - l • x = l • (y - x) := (smul_sub l y x).symm
    exact (show l • y - l • x ∈ IntFuture from this ▸ smul_mem_intFuture h hl)
  · intro h
    have hsub : l • y - l • x = l • (y - x) := (smul_sub l y x).symm
    have h' : l • (y - x) ∈ IntFuture := hsub ▸ h
    have := smul_mem_intFuture h' (inv_pos.2 hl)
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hl), one_smul] at this

/-- The same for the non-strict relation. -/
theorem dil_CLe_iff {l : ℝ} (hl : 0 < l) (x y : Spin) : CLe x y ↔ CLe (l • x) (l • y) := by
  constructor
  · intro h
    have hsub : l • y - l • x = l • (y - x) := (smul_sub l y x).symm
    exact (show l • y - l • x ∈ ConeS from hsub ▸ smul_mem_coneS h hl.le)
  · intro h
    have hsub : l • y - l • x = l • (y - x) := (smul_sub l y x).symm
    have h' : l • (y - x) ∈ ConeS := hsub ▸ h
    have := smul_mem_coneS h' (le_of_lt (inv_pos.2 hl))
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hl), one_smul] at this

/-- **Issue B, refutation form.**  There is a bijection of the carrier which preserves the
chronological order in both directions and does *not* preserve the intrinsic bilinear form.
Hence no reconstruction of the form — a fortiori of any normalization or "scale" — from the
chronological relation alone is possible. -/
theorem order_does_not_determine_the_form :
    ∃ l : ℝ, 0 < l ∧
      (∀ x y : Spin, CLt x y ↔ CLt (l • x) (l • y)) ∧
      (∃ x y : Spin, BS (l • x) (l • y) ≠ BS x y) := by
  refine ⟨2, by norm_num, fun x y => dil_CLt_iff (by norm_num) x y, ⟨sOne, sOne, ?_⟩⟩
  rw [BS_dil, BS_self]
  simp only [NS_def, sOne, sip]
  norm_num

/-- A positive dilation with `l ≠ 1` is not an element of the wide intrinsic automorphism
group: it does not preserve `N_𝒮`. -/
theorem dil_not_NS_preserving {l : ℝ} (hl : l ^ 2 ≠ 1) : ¬ (∀ x : Spin, NS (l • x) = NS x) := by
  intro h
  have := h sOne
  rw [NS_smul] at this
  simp only [NS_def, sOne, sip] at this
  apply hl
  simpa using this

/-! ## The cone relative to the quadratic form alone -/

/-- **Issue A (central).**  The linear involution `x ↦ -x` preserves the intrinsic quadratic
form exactly, but does not preserve the square cone.  Therefore the cone is *not* determined
by `(𝒮, N_𝒮)` alone — although it *is* determined by the Jordan product, being by definition
the set of Jordan squares. -/
theorem cone_not_determined_by_norm :
    (∀ x : Spin, NS (-x) = NS x) ∧ sOne ∈ ConeS ∧ (-sOne) ∉ ConeS := by
  refine ⟨fun x => ?_, one_mem_coneS, ?_⟩
  · show (-x.1) ^ 2 - sip (-x.2) (-x.2) = x.1 ^ 2 - sip x.2 x.2
    rw [show (-x.2) = (-1 : ℝ) • x.2 by funext i; simp, sip_smul_self]
    ring
  · intro h
    have := coneS_fst_nonneg h
    have h1 : ((-sOne : Spin)).1 = -1 := by simp [sOne]
    rw [h1] at this
    linarith

/-- The cone, however, is literally a function of the Jordan product: it is by definition the
set of Jordan squares.  (Recorded as an explicit statement so that the "derived" side of the
level distinction is visible in Lean as well.) -/
theorem cone_is_the_set_of_jordan_squares :
    ConeS = {x : Spin | ∃ y : Spin, x = sJ y y} := rfl

/-! ## Packaged endpoint -/

/-- **Task 29, probe 1.**  Packaged: positive dilations are chronological automorphisms that
rescale the form (so the order fixes no scale), and the negation preserves the form but not
the cone (so the cone is extra data relative to `(𝒮, N_𝒮)` while being derived from the
Jordan product). -/
theorem task29_scale_and_cone_levels :
    (∀ l : ℝ, 0 < l → ∀ x y : Spin, (CLt x y ↔ CLt (l • x) (l • y))) ∧
      (∀ l : ℝ, ∀ x y : Spin, BS (l • x) (l • y) = l ^ 2 * BS x y) ∧
      (∃ l : ℝ, 0 < l ∧ (∀ x y : Spin, CLt x y ↔ CLt (l • x) (l • y)) ∧
        ∃ x y : Spin, BS (l • x) (l • y) ≠ BS x y) ∧
      ((∀ x : Spin, NS (-x) = NS x) ∧ sOne ∈ ConeS ∧ (-sOne) ∉ ConeS) :=
  ⟨fun _ hl => dil_CLt_iff hl, BS_dil, order_does_not_determine_the_form,
    cone_not_determined_by_norm⟩

end Task29
