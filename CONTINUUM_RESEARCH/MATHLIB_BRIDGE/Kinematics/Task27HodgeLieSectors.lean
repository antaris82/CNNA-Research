import Kinematics.CompatibilityImports
import Kinematics.Task11BivectorLie
import Mathlib.Algebra.Lie.BaseChange
import Kinematics.Task11HodgeSplit

/-!
# Task 27 : Hodge-sector Lie-bracket closure

Two intrinsic structures built earlier are tested against each other here:

* the real Lie bracket `Task11.bracketL` on the exterior square `Λ²𝒮` (Task 11, transported
  from the commutator of `B_𝒮`-skew endomorphisms through `Task10.Phi0`);
* the Hodge operator `Task10.hodgeStar` of `(B_𝒮, volS)`, with `⋆² = -I` (Task 10), and its
  scalar extension `Task11.hodgeC` with the eigenspaces `Task11.LamPlus`, `Task11.LamMinus`.

The central obligation is whether `⋆` lies in the *centroid* of the bracket.  It does, in both
slots and with the positive sign (`hodgeStar_lie_left`, `hodgeStar_lie_right`); no definition
was altered and no sign correction was required.  The proof is intrinsic and computational: it
reads both operations in the six coordinates of `Task10.zmap` (`Phi0_zmap_apply_explicit`,
`brCoord`, `bracketL_zmap`, `Task10.hodgeCoord`), so no Lorentz matrix model, Clifford
comparison or standard Lie-algebra identification is used.

After scalar extension to `Task11.LamC = ℂ ⊗[ℝ] Λ²𝒮` with Mathlib's generic base-change Lie
algebra structure, the centroid property gives

* `⁅Λ²₊, Λ²₊⁆ ⊆ Λ²₊`  (`lamPlus_lie_mem`),
* `⁅Λ²₋, Λ²₋⁆ ⊆ Λ²₋`  (`lamMinus_lie_mem`),
* `⁅Λ²₊, Λ²₋⁆ = 0`     (`lamPlus_lamMinus_lie_eq_zero`),

and in fact each sector is a complex Lie ideal.  Neither sector is identified with any
standard Lie algebra here.
-/

noncomputable section

namespace Task27

open Task9 Task10 Task11

/-- Explicit componentwise action of `Φ₀ (zmap c)` on the carrier. -/
theorem Phi0_zmap_apply_explicit (c : Fin 6 → ℝ) (x : Spin) :
    Phi0 (zmap c) x =
      (c 0 * x.2 0 + c 1 * x.2 1 + c 2 * x.2 2,
        ![c 0 * x.1 - c 3 * x.2 1 - c 4 * x.2 2,
          c 1 * x.1 + c 3 * x.2 0 - c 5 * x.2 2,
          c 2 * x.1 + c 4 * x.2 0 + c 5 * x.2 1]) := by
  rw [Phi0_zmap_apply]
  simp only [Kend_apply, BS_eq, sip, sOne, bvec, evec]
  apply Prod.ext
  · simp
  · funext j
    fin_cases j <;> simp [evec] <;> ring

/-- The bracket read in the six intrinsic coordinates of `zmap`. -/
def brCoord (c d : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![c 1 * d 3 + c 2 * d 4 - c 4 * d 2 - c 3 * d 1,
    c 2 * d 5 - c 0 * d 3 + c 3 * d 0 - c 5 * d 2,
    -(c 0 * d 4) - c 1 * d 5 + c 5 * d 1 + c 4 * d 0,
    c 4 * d 5 - c 5 * d 4 - c 0 * d 1 + c 1 * d 0,
    c 5 * d 3 - c 3 * d 5 + c 2 * d 0 - c 0 * d 2,
    c 3 * d 4 - c 4 * d 3 - c 1 * d 2 + c 2 * d 1]

/-- The intrinsic Lie bracket in the six `zmap` coordinates. -/
theorem bracketL_zmap (c d : Fin 6 → ℝ) :
    bracketL (zmap c) (zmap d) = zmap (brCoord c d) := by
  apply Phi0_injective
  rw [Phi0_bracketL]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Phi0_zmap_apply_explicit, brCoord]
  apply Prod.ext
  · simp
    ring
  · funext j
    fin_cases j <;> simp <;> ring

/-! ## The real centroid identities -/

theorem hodgeCoord_brCoord_left (c d : Fin 6 → ℝ) :
    hodgeCoord (brCoord c d) = brCoord (hodgeCoord c) d := by
  funext i
  fin_cases i <;> simp [hodgeCoord, brCoord] <;> ring

theorem hodgeCoord_brCoord_right (c d : Fin 6 → ℝ) :
    hodgeCoord (brCoord c d) = brCoord c (hodgeCoord d) := by
  funext i
  fin_cases i <;> simp [hodgeCoord, brCoord] <;> ring

/-- **Task 27, central real theorem (left form).**  `⋆⁡[x,y] = [⋆x, y]`. -/
theorem hodgeStar_lie_left (x y : ⋀[ℝ]^2 Spin) :
    hodgeStar ⁅x, y⁆ = ⁅hodgeStar x, y⁆ := by
  obtain ⟨c, rfl⟩ := zmap_surjective x
  obtain ⟨d, rfl⟩ := zmap_surjective y
  rw [Task11.lie_def, Task11.lie_def, bracketL_zmap, hodgeStar_zmap, hodgeStar_zmap,
    bracketL_zmap, hodgeCoord_brCoord_left]

/-- **Task 27, central real theorem (right form).**  `⋆⁡[x,y] = [x, ⋆y]`. -/
theorem hodgeStar_lie_right (x y : ⋀[ℝ]^2 Spin) :
    hodgeStar ⁅x, y⁆ = ⁅x, hodgeStar y⁆ := by
  obtain ⟨c, rfl⟩ := zmap_surjective x
  obtain ⟨d, rfl⟩ := zmap_surjective y
  rw [Task11.lie_def, Task11.lie_def, bracketL_zmap, hodgeStar_zmap, hodgeStar_zmap,
    bracketL_zmap, hodgeCoord_brCoord_right]

/-! ## The complexified Lie algebra

`Task11.LamC` is `ℂ ⊗[ℝ] (⋀[ℝ]^2 Spin)`; the bracket used below is Mathlib's generic
extension-of-scalars Lie algebra structure `LieAlgebra.ExtendScalars` on that tensor
product, not a new project primitive.  The following restatements of the standard
bilinearity lemmas are needed only because the ambient `Bracket` instance found by
elaboration is the (definitionally equal) base-change one. -/

open scoped TensorProduct

/-- The base-change bracket on `Λ²_ℂ𝒮` on pure tensors: `[c ⊗ x, d ⊗ y] = cd ⊗ [x,y]`. -/
theorem lamC_bracket_tmul (s t : ℂ) (x y : ⋀[ℝ]^2 Spin) :
    (⁅s ⊗ₜ[ℝ] x, t ⊗ₜ[ℝ] y⁆ : LamC) = (s * t) ⊗ₜ[ℝ] ⁅x, y⁆ :=
  LieAlgebra.ExtendScalars.bracket_tmul _ _ _ _ _ _ _ _

theorem lamC_zero_lie (y : LamC) : ⁅(0 : LamC), y⁆ = 0 := zero_lie y

theorem lamC_lie_zero (x : LamC) : ⁅x, (0 : LamC)⁆ = 0 := lie_zero x

theorem lamC_add_lie (x y z : LamC) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := add_lie x y z

theorem lamC_lie_add (x y z : LamC) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := lie_add x y z

theorem lamC_smul_lie (c : ℂ) (x y : LamC) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := smul_lie c x y

theorem lamC_lie_smul (c : ℂ) (x y : LamC) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := lie_smul c x y

theorem lamC_lie_neg (x y : LamC) : ⁅x, -y⁆ = -⁅x, y⁆ := lie_neg x y

theorem lamC_lie_skew (x y : LamC) : ⁅x, y⁆ = -⁅y, x⁆ := (lie_skew x y).symm

/-! ## The complexified centroid identities -/

/-- **Task 27 (complexified, left form).**  `⋆_ℂ ⁅x,y⁆ = ⁅⋆_ℂ x, y⁆`. -/
theorem hodgeC_lie_left (x y : LamC) : hodgeC ⁅x, y⁆ = ⁅hodgeC x, y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
      induction y using TensorProduct.inductionOn with
      | tmul t b =>
          rw [lamC_bracket_tmul, hodgeC_tmul, hodgeC_tmul, lamC_bracket_tmul,
            hodgeStar_lie_left]
      | add b₁ b₂ hb₁ hb₂ => rw [lamC_lie_add, map_add, hb₁, hb₂, ← lamC_lie_add]
  | add a₁ a₂ ha₁ ha₂ => rw [lamC_add_lie, map_add, ha₁, ha₂, map_add, ← lamC_add_lie]

/-- **Task 27 (complexified, right form).**  `⋆_ℂ ⁅x,y⁆ = ⁅x, ⋆_ℂ y⁆`. -/
theorem hodgeC_lie_right (x y : LamC) : hodgeC ⁅x, y⁆ = ⁅x, hodgeC y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
      induction y using TensorProduct.inductionOn with
      | tmul t b =>
          rw [lamC_bracket_tmul, hodgeC_tmul, hodgeC_tmul, lamC_bracket_tmul,
            hodgeStar_lie_right]
      | add b₁ b₂ hb₁ hb₂ => rw [lamC_lie_add, map_add, hb₁, hb₂, map_add, ← lamC_lie_add]
  | add a₁ a₂ ha₁ ha₂ => rw [lamC_add_lie, map_add, ha₁, ha₂, ← lamC_add_lie]

/-! ## Membership in the two Hodge eigenspaces -/

theorem mem_LamPlus_iff {x : LamC} : x ∈ LamPlus ↔ hodgeC x = Complex.I • x := by
  simp [LamPlus, LinearMap.mem_ker, sub_eq_zero]

theorem mem_LamMinus_iff {x : LamC} : x ∈ LamMinus ↔ hodgeC x = -(Complex.I • x) := by
  rw [LamMinus, LinearMap.mem_ker]
  constructor
  · intro h
    have : hodgeC x + Complex.I • x = 0 := by
      simpa [LinearMap.add_apply] using h
    linear_combination (norm := module) this
  · intro h
    have : hodgeC x + Complex.I • x = 0 := by rw [h]; module
    simpa [LinearMap.add_apply] using this

/-! ## Same-sector closure and cross-sector vanishing -/

/-- One factor in `Λ²₊` already forces the bracket into `Λ²₊` (left slot). -/
theorem lamPlus_lie_mem_left {x : LamC} (hx : x ∈ LamPlus) (y : LamC) :
    ⁅x, y⁆ ∈ LamPlus := by
  rw [mem_LamPlus_iff] at hx ⊢
  rw [hodgeC_lie_left, hx, lamC_smul_lie]

/-- One factor in `Λ²₊` already forces the bracket into `Λ²₊` (right slot). -/
theorem lamPlus_lie_mem_right {x : LamC} (hx : x ∈ LamPlus) (y : LamC) :
    ⁅y, x⁆ ∈ LamPlus := by
  rw [mem_LamPlus_iff] at hx ⊢
  rw [hodgeC_lie_right, hx, lamC_lie_smul]

/-- One factor in `Λ²₋` already forces the bracket into `Λ²₋` (left slot). -/
theorem lamMinus_lie_mem_left {x : LamC} (hx : x ∈ LamMinus) (y : LamC) :
    ⁅x, y⁆ ∈ LamMinus := by
  rw [mem_LamMinus_iff] at hx ⊢
  rw [hodgeC_lie_left, hx, neg_lie, lamC_smul_lie]

/-- One factor in `Λ²₋` already forces the bracket into `Λ²₋` (right slot). -/
theorem lamMinus_lie_mem_right {x : LamC} (hx : x ∈ LamMinus) (y : LamC) :
    ⁅y, x⁆ ∈ LamMinus := by
  rw [mem_LamMinus_iff] at hx ⊢
  rw [hodgeC_lie_right, hx, lamC_lie_neg, lamC_lie_smul]

/-- **Task 27.**  `⁅Λ²₊, Λ²₊⁆ ⊆ Λ²₊`. -/
theorem lamPlus_lie_mem {x y : LamC} : x ∈ LamPlus → y ∈ LamPlus → ⁅x, y⁆ ∈ LamPlus :=
  fun hx _ => lamPlus_lie_mem_left hx y

/-- **Task 27.**  `⁅Λ²₋, Λ²₋⁆ ⊆ Λ²₋`. -/
theorem lamMinus_lie_mem {x y : LamC} : x ∈ LamMinus → y ∈ LamMinus → ⁅x, y⁆ ∈ LamMinus :=
  fun hx _ => lamMinus_lie_mem_left hx y

/-- **Task 27 (cross bracket).**  `⁅Λ²₊, Λ²₋⁆ = 0`. -/
theorem lamPlus_lamMinus_lie_eq_zero {x y : LamC} (hx : x ∈ LamPlus) (hy : y ∈ LamMinus) :
    ⁅x, y⁆ = 0 := by
  rw [mem_LamPlus_iff] at hx
  rw [mem_LamMinus_iff] at hy
  have h1 : hodgeC ⁅x, y⁆ = Complex.I • ⁅x, y⁆ := by
    rw [hodgeC_lie_left, hx, lamC_smul_lie]
  have h2 : hodgeC ⁅x, y⁆ = -(Complex.I • ⁅x, y⁆) := by
    rw [hodgeC_lie_right, hy, lamC_lie_neg, lamC_lie_smul]
  have h3 : (2 * Complex.I) • (⁅x, y⁆ : LamC) = 0 := by
    have h4 : Complex.I • (⁅x, y⁆ : LamC) = -(Complex.I • ⁅x, y⁆) := h1.symm.trans h2
    linear_combination (norm := module) h4
  rcases smul_eq_zero.mp h3 with h | h
  · exact absurd h (by simp [Complex.ext_iff])
  · exact h

/-- **Task 27 (cross bracket, other order).**  `⁅Λ²₋, Λ²₊⁆ = 0`. -/
theorem lamMinus_lamPlus_lie_eq_zero {x y : LamC} (hx : x ∈ LamMinus) (hy : y ∈ LamPlus) :
    ⁅x, y⁆ = 0 := by
  rw [lamC_lie_skew, lamPlus_lamMinus_lie_eq_zero hy hx, neg_zero]

/-! ## Packaging the two sectors as complex Lie subalgebras -/

/-- The self-dual sector as a complex Lie subalgebra of `Λ²_ℂ𝒮`. -/
def LamPlusLie : LieSubalgebra ℂ LamC where
  __ := LamPlus
  lie_mem' := lamPlus_lie_mem

/-- The anti-self-dual sector as a complex Lie subalgebra of `Λ²_ℂ𝒮`. -/
def LamMinusLie : LieSubalgebra ℂ LamC where
  __ := LamMinus
  lie_mem' := lamMinus_lie_mem

@[simp] theorem LamPlusLie_toSubmodule : (LamPlusLie : Submodule ℂ LamC) = LamPlus := rfl

@[simp] theorem LamMinusLie_toSubmodule : (LamMinusLie : Submodule ℂ LamC) = LamMinus := rfl

/-- The self-dual sector is in fact a complex Lie ideal of `Λ²_ℂ𝒮`. -/
def LamPlusIdeal : LieIdeal ℂ LamC where
  __ := LamPlus
  lie_mem := fun {x _} hm => lamPlus_lie_mem_right hm x

/-- The anti-self-dual sector is in fact a complex Lie ideal of `Λ²_ℂ𝒮`. -/
def LamMinusIdeal : LieIdeal ℂ LamC where
  __ := LamMinus
  lie_mem := fun {x _} hm => lamMinus_lie_mem_right hm x

@[simp] theorem LamPlusIdeal_toSubmodule : (LamPlusIdeal : Submodule ℂ LamC) = LamPlus := rfl

@[simp] theorem LamMinusIdeal_toSubmodule : (LamMinusIdeal : Submodule ℂ LamC) = LamMinus := rfl

end Task27
