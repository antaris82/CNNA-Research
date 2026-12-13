import Kinematics.CompatibilityImports
import Kinematics.Task28HodgeGL

/-!
# Task 29 — probe 4: packaging the sector action as a genuine representation (issue H)

Task 28 proved, for the Hodge sectors of the complexified bivector space, the *pointwise*
statements

* `Task28.lamCMap_lie` — the complexified induced action preserves the bracket;
* `Task28.lamCMap_mem_lamPlus` / `lamCMap_mem_lamMinus` — for `L ∈ G_L` each sector is
  mapped into itself;

and its prose then speaks of "`G_L` acting on each sector by complex Lie automorphisms".
The audit finds that no bundled homomorphism was actually constructed.  The missing
ingredients — functoriality of the complexified action and invertibility on the sector —
are elementary, so the packaging is carried out here:

* `Task29.lamCMap_comp`, `Task29.lamCMap_id` : functoriality;
* `Task29.sectorRep` : for any `G_L`-invariant complex subspace `p ≤ Λ²_ℂ𝒮`, a **monoid
  homomorphism** `G_L →* (p ≃ₗ[ℂ] p)`;
* `Task29.repPlus`, `Task29.repMinus` : the two Hodge sectors as complex `G_L`-representations;
* `Task29.task29_sector_representations` : the packaged endpoint, including bracket
  preservation, so that each `ρ(L)` is a complex Lie automorphism of the sector.

The classification of issue H is therefore `DIRECTLY DERIVABLE BUT UNPACKAGED` in Task 28,
and `PROVED` after this probe.
-/

noncomputable section

namespace Task29

open Task9 Task10 Task11 Task28

/-! ## Functoriality of the complexified induced action -/

theorem lamCMap_comp (L M : Spin →ₗ[ℝ] Spin) (x : LamC) :
    lamCMap L (lamCMap M x) = lamCMap (L.comp M) x := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
      rw [lamCMap_tmul, lamCMap_tmul, lamCMap_tmul]
      exact congrArg (fun w : ⋀[ℝ]^2 Spin => c ⊗ₜ[ℝ] w)
        (congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T z) (wedgeMap_comp L M))
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

theorem lamCMap_id (x : LamC) : lamCMap (LinearMap.id : Spin →ₗ[ℝ] Spin) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
      rw [lamCMap_tmul]
      exact congrArg (fun w : ⋀[ℝ]^2 Spin => c ⊗ₜ[ℝ] w)
        (congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T z) wedgeMap_id)
  | add a b ha hb => rw [map_add, ha, hb]

/-! ## A representation on any invariant complex subspace -/

variable (p : Submodule ℂ LamC)
  (hp : ∀ L : Spin ≃ₗ[ℝ] Spin, L ∈ GLor → ∀ x ∈ p, lamCMap (L : Spin →ₗ[ℝ] Spin) x ∈ p)

/-- The action of a single group element, restricted to an invariant subspace. -/
def sectorMap (L : GLor) : p →ₗ[ℂ] p :=
  LinearMap.restrict (lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin))
    (fun x hx => hp (L : Spin ≃ₗ[ℝ] Spin) L.2 x hx)

@[simp] theorem sectorMap_coe (L : GLor) (x : p) :
    ((sectorMap p hp L x : p) : LamC)
      = lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) (x : LamC) := rfl

theorem sectorMap_mul (L M : GLor) (x : p) :
    sectorMap p hp (L * M) x = sectorMap p hp L (sectorMap p hp M x) := by
  apply Subtype.ext
  rw [sectorMap_coe, sectorMap_coe, sectorMap_coe, lamCMap_comp]
  rfl

theorem sectorMap_one (x : p) : sectorMap p hp 1 x = x := by
  apply Subtype.ext
  rw [sectorMap_coe]
  exact lamCMap_id (x : LamC)

/-- The action of a single group element as a linear **equivalence** of the invariant
subspace: the inverse group element supplies the inverse map. -/
def sectorEquiv (L : GLor) : p ≃ₗ[ℂ] p :=
  LinearEquiv.ofLinearMap (sectorMap p hp L) (sectorMap p hp L⁻¹)
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, ← sectorMap_mul, mul_inv_cancel, sectorMap_one]
      rfl)
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, ← sectorMap_mul, inv_mul_cancel, sectorMap_one]
      rfl)

@[simp] theorem sectorEquiv_apply (L : GLor) (x : p) :
    sectorEquiv p hp L x = sectorMap p hp L x := rfl

/-- **Issue H, packaging.**  A `G_L`-invariant complex subspace of `Λ²_ℂ𝒮` carries a genuine
complex representation of the intrinsic Lorentz group. -/
def sectorRep : GLor →* (p ≃ₗ[ℂ] p) where
  toFun := sectorEquiv p hp
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro x
    exact sectorMap_one p hp x
  map_mul' L M := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro x
    exact sectorMap_mul p hp L M x

@[simp] theorem sectorRep_coe (L : GLor) (x : p) :
    ((sectorRep p hp L x : p) : LamC)
      = lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) (x : LamC) := rfl

/-! ## The two Hodge sectors -/

theorem lamPlus_invariant (L : Spin ≃ₗ[ℝ] Spin) (hL : L ∈ GLor) (x : LamC)
    (hx : x ∈ LamPlus) : lamCMap (L : Spin →ₗ[ℝ] Spin) x ∈ LamPlus :=
  lamCMap_mem_lamPlus hL hx

theorem lamMinus_invariant (L : Spin ≃ₗ[ℝ] Spin) (hL : L ∈ GLor) (x : LamC)
    (hx : x ∈ LamMinus) : lamCMap (L : Spin →ₗ[ℝ] Spin) x ∈ LamMinus :=
  lamCMap_mem_lamMinus hL hx

/-- The self-dual sector as a complex representation of `G_L`. -/
def repPlus : GLor →* (LamPlus ≃ₗ[ℂ] LamPlus) := sectorRep LamPlus lamPlus_invariant

/-- The anti-self-dual sector as a complex representation of `G_L`. -/
def repMinus : GLor →* (LamMinus ≃ₗ[ℂ] LamMinus) := sectorRep LamMinus lamMinus_invariant

/-- Each `ρ(L)` is a Lie automorphism: the bracket of the ambient complexified Lie algebra —
hence also the bracket of each sector, which is a Lie ideal — is preserved. -/
theorem rep_preserves_bracket (L : GLor) (x y : LamC) :
    lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) ⁅x, y⁆
      = ⁅lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) x,
          lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) y⁆ :=
  lamCMap_lie (GLor_BS L.2) x y

/-- **Packaged endpoint of probe 4.**  Both Hodge sectors carry genuine complex
representations of `G_L`, given by the complexified induced action, and every group element
acts by a complex Lie automorphism. -/
theorem task29_sector_representations :
    (∀ (L : GLor) (x : LamPlus),
        ((repPlus L x : LamPlus) : LamC)
          = lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) (x : LamC)) ∧
      (∀ (L : GLor) (x : LamMinus),
        ((repMinus L x : LamMinus) : LamC)
          = lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) (x : LamC)) ∧
      (∀ (L : GLor) (x y : LamC),
        lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) ⁅x, y⁆
          = ⁅lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) x,
              lamCMap (((L : Spin ≃ₗ[ℝ] Spin)) : Spin →ₗ[ℝ] Spin) y⁆) :=
  ⟨fun _L _x => rfl, fun _L _x => rfl, rep_preserves_bracket⟩

end Task29
