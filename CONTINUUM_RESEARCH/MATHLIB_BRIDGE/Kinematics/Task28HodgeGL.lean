import Kinematics.CompatibilityImports
import Kinematics.Task11BivectorLie
import Kinematics.Task11HodgeEquivariance
import Kinematics.Task27HodgeLieSectors

/-!
# Task 28 — probe 2: the group branch acting on the Hodge sectors

This second-generation probe consumes:

* the **group branch** output `G_L` (`Task10.GLor`) together with its induced action on
  bivectors `Λ²L` (`Task11.wedgeMap`) and the equivariance of `⋆` (`Task11.hodge_equivariant`);
* the **bivector/Lie branch** output: the intrinsic bracket `Task11.bracketL`;
* the **Hodge branch** output: the complexification `Λ²_ℂ𝒮` and the eigenspaces
  `Task11.LamPlus`, `Task11.LamMinus`, with the Task-27 fact that they are complex Lie ideals.

and produces structure that none of them has separately:

1. `Task28.wedgeMap_bracketL` — the induced action of any `B_𝒮`-preserving automorphism is a
   **Lie algebra automorphism** of `(Λ²𝒮, ⁅·,·⁆)` (only `B`-preservation is used, not `det = 1`);
2. `Task28.lamCMap_lie` — the same on the complexification;
3. `Task28.lamCMap_mem_lamPlus` / `Task28.lamCMap_mem_lamMinus` — for `L ∈ G_L` the complexified
   action **preserves each Hodge sector**: each sector is a complex `G_L`-module and, with (2)
   and Task 27, a complex Lie algebra on which `G_L` acts by complex Lie automorphisms;
4. `Task28.lamCMap_lamPlus_to_lamMinus` — a `B_𝒮`-preserving automorphism with `det = -1`
   **exchanges the two sectors**.  This upgrades the Task-27 statement about relabelling `⋆`
   to an explicit intertwining map between the two ideals.
-/

namespace Task28

open Task9 Task10 Task11

open scoped TensorProduct

/-! ## The skew endomorphism attached to a bivector under a `B`-preserving map -/

/-- `K_{Lu,Lv}(Lx) = L (K_{u,v} x)` for `B_𝒮`-preserving `L`. -/
theorem Kend_map {L : Spin ≃ₗ[ℝ] Spin} (hB : ∀ x y, BS (L x) (L y) = BS x y) (u v x : Spin) :
    Kend (L u) (L v) (L x) = L (Kend u v x) := by
  simp [Kend_apply, hB, map_sub, map_smul]

/-- **Conjugation formula.**  `Φ₀(Λ²L z) ∘ L = L ∘ Φ₀(z)`. -/
theorem Phi0_wedgeMap_conj {L : Spin ≃ₗ[ℝ] Spin} (hB : ∀ x y, BS (L x) (L y) = BS x y)
    (z : ⋀[ℝ]^2 Spin) :
    Phi0 (wedgeMap (L : Spin →ₗ[ℝ] Spin) z) * (L : Spin →ₗ[ℝ] Spin)
      = (L : Spin →ₗ[ℝ] Spin) * Phi0 z := by
  have hmap :
      (LinearMap.mulRight ℝ ((L : Spin →ₗ[ℝ] Spin) : Module.End ℝ Spin)).comp
          (Phi0.comp (wedgeMap (L : Spin →ₗ[ℝ] Spin)))
        = (LinearMap.mulLeft ℝ ((L : Spin →ₗ[ℝ] Spin) : Module.End ℝ Spin)).comp Phi0 := by
    refine ext_bivector ?_
    intro u v
    have hL : wedgeMap (L : Spin →ₗ[ℝ] Spin) (wedge u v) = wedge (L u) (L v) :=
      wedgeMap_wedge _ u v
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hL,
      Phi0_wedge]
    refine LinearMap.ext ?_
    intro x
    exact Kend_map hB u v x
  exact congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] Module.End ℝ Spin => T z) hmap

/-! ## The induced action is a Lie algebra automorphism -/

/-- **Probe 2a.**  For every `B_𝒮`-preserving automorphism `L`, the induced map `Λ²L` on the
exterior square preserves the intrinsic bivector bracket. -/
theorem wedgeMap_bracketL {L : Spin ≃ₗ[ℝ] Spin} (hB : ∀ x y, BS (L x) (L y) = BS x y)
    (a b : ⋀[ℝ]^2 Spin) :
    wedgeMap (L : Spin →ₗ[ℝ] Spin) ⁅a, b⁆
      = ⁅wedgeMap (L : Spin →ₗ[ℝ] Spin) a, wedgeMap (L : Spin →ₗ[ℝ] Spin) b⁆ := by
  set Lm : Module.End ℝ Spin := (L : Spin →ₗ[ℝ] Spin) with hLm
  set Ls : Module.End ℝ Spin := ((L.symm : Spin ≃ₗ[ℝ] Spin) : Spin →ₗ[ℝ] Spin) with hLs
  have hcancel : Lm * Ls = 1 := by
    refine LinearMap.ext ?_
    intro x
    show L (L.symm x) = x
    simp
  have hA := Phi0_wedgeMap_conj hB a
  have hB' := Phi0_wedgeMap_conj hB b
  have hab := Phi0_wedgeMap_conj hB (⁅a, b⁆ : ⋀[ℝ]^2 Spin)
  have key : Phi0 (wedgeMap Lm ⁅a, b⁆) * Lm
      = Phi0 (⁅wedgeMap Lm a, wedgeMap Lm b⁆ : ⋀[ℝ]^2 Spin) * Lm := by
    calc Phi0 (wedgeMap Lm ⁅a, b⁆) * Lm = Lm * Phi0 (⁅a, b⁆ : ⋀[ℝ]^2 Spin) := hab
      _ = Lm * (Phi0 a * Phi0 b - Phi0 b * Phi0 a) := by rw [lie_def, Phi0_bracketL]
      _ = (Lm * Phi0 a) * Phi0 b - (Lm * Phi0 b) * Phi0 a := by
            rw [mul_sub, ← mul_assoc, ← mul_assoc]
      _ = (Phi0 (wedgeMap Lm a) * Lm) * Phi0 b - (Phi0 (wedgeMap Lm b) * Lm) * Phi0 a := by
            rw [hA, hB']
      _ = Phi0 (wedgeMap Lm a) * (Lm * Phi0 b) - Phi0 (wedgeMap Lm b) * (Lm * Phi0 a) := by
            rw [mul_assoc, mul_assoc]
      _ = Phi0 (wedgeMap Lm a) * (Phi0 (wedgeMap Lm b) * Lm)
            - Phi0 (wedgeMap Lm b) * (Phi0 (wedgeMap Lm a) * Lm) := by rw [hA, hB']
      _ = (Phi0 (wedgeMap Lm a) * Phi0 (wedgeMap Lm b)
            - Phi0 (wedgeMap Lm b) * Phi0 (wedgeMap Lm a)) * Lm := by
            rw [sub_mul, mul_assoc, mul_assoc]
      _ = Phi0 (⁅wedgeMap Lm a, wedgeMap Lm b⁆ : ⋀[ℝ]^2 Spin) * Lm := by
            rw [lie_def, Phi0_bracketL]
  refine Phi0_injective ?_
  have := congrArg (fun T : Module.End ℝ Spin => T * Ls) key
  simpa [mul_assoc, hcancel] using this

/-! ## Complexified action -/

/-- The complexified induced action on `Λ²_ℂ𝒮`. -/
noncomputable def lamCMap (L : Spin →ₗ[ℝ] Spin) : LamC →ₗ[ℂ] LamC :=
  LinearMap.baseChange ℂ (wedgeMap L)

@[simp] theorem lamCMap_tmul (L : Spin →ₗ[ℝ] Spin) (c : ℂ) (z : ⋀[ℝ]^2 Spin) :
    lamCMap L (c ⊗ₜ[ℝ] z) = c ⊗ₜ[ℝ] wedgeMap L z := rfl

/-- **Probe 2b.**  The complexified action preserves the bracket of `Λ²_ℂ𝒮`. -/
theorem lamCMap_lie {L : Spin ≃ₗ[ℝ] Spin} (hB : ∀ x y, BS (L x) (L y) = BS x y) (x y : LamC) :
    lamCMap (L : Spin →ₗ[ℝ] Spin) ⁅x, y⁆
      = ⁅lamCMap (L : Spin →ₗ[ℝ] Spin) x, lamCMap (L : Spin →ₗ[ℝ] Spin) y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
      induction y using TensorProduct.inductionOn with
      | tmul t b =>
          rw [Task27.lamC_bracket_tmul, lamCMap_tmul, lamCMap_tmul, lamCMap_tmul,
            Task27.lamC_bracket_tmul, wedgeMap_bracketL hB]
      | add b₁ b₂ hb₁ hb₂ =>
          rw [Task27.lamC_lie_add, map_add, hb₁, hb₂, map_add, ← Task27.lamC_lie_add]
  | add a₁ a₂ ha₁ ha₂ =>
      rw [Task27.lamC_add_lie, map_add, ha₁, ha₂, map_add, ← Task27.lamC_add_lie]

/-- The complexified action commutes with `⋆_ℂ` whenever `Λ²L` commutes with `⋆`. -/
theorem hodgeC_lamCMap_comm {L : Spin →ₗ[ℝ] Spin}
    (h : (wedgeMap L).comp hodgeStar = hodgeStar.comp (wedgeMap L)) (x : LamC) :
    hodgeC (lamCMap L x) = lamCMap L (hodgeC x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
      have hz : wedgeMap L (hodgeStar z) = hodgeStar (wedgeMap L z) :=
        congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T z) h
      rw [lamCMap_tmul, hodgeC_tmul, hodgeC_tmul, lamCMap_tmul, hz]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The complexified action anticommutes with `⋆_ℂ` whenever `Λ²L` anticommutes with `⋆`. -/
theorem hodgeC_lamCMap_anticomm {L : Spin →ₗ[ℝ] Spin}
    (h : hodgeStar.comp (wedgeMap L) = -((wedgeMap L).comp hodgeStar)) (x : LamC) :
    hodgeC (lamCMap L x) = -lamCMap L (hodgeC x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
      have hz : hodgeStar (wedgeMap L z) = -wedgeMap L (hodgeStar z) :=
        congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T z) h
      rw [lamCMap_tmul, hodgeC_tmul, hodgeC_tmul, lamCMap_tmul, hz, TensorProduct.tmul_neg]
  | add a b ha hb => simp only [map_add, ha, hb, neg_add]

/-! ## Sector preservation -/

/-- **Probe 2c.**  For `L ∈ G_L` the complexified action preserves the self-dual sector. -/
theorem lamCMap_mem_lamPlus {L : Spin ≃ₗ[ℝ] Spin} (hL : L ∈ GLor) {x : LamC}
    (hx : x ∈ LamPlus) : lamCMap (L : Spin →ₗ[ℝ] Spin) x ∈ LamPlus := by
  rw [Task27.mem_LamPlus_iff] at hx ⊢
  rw [hodgeC_lamCMap_comm (hodge_equivariant hL), hx, map_smul]

/-- **Probe 2c.**  For `L ∈ G_L` the complexified action preserves the anti-self-dual sector. -/
theorem lamCMap_mem_lamMinus {L : Spin ≃ₗ[ℝ] Spin} (hL : L ∈ GLor) {x : LamC}
    (hx : x ∈ LamMinus) : lamCMap (L : Spin →ₗ[ℝ] Spin) x ∈ LamMinus := by
  rw [Task27.mem_LamMinus_iff] at hx ⊢
  rw [hodgeC_lamCMap_comm (hodge_equivariant hL), hx, map_neg, map_smul]

/-- Packaged form: each Hodge sector is a `G_L`-invariant complex subspace. -/
theorem lamPlus_map_le {L : Spin ≃ₗ[ℝ] Spin} (hL : L ∈ GLor) :
    Submodule.map (lamCMap (L : Spin →ₗ[ℝ] Spin)) LamPlus ≤ LamPlus := by
  rintro y ⟨x, hx, rfl⟩
  exact lamCMap_mem_lamPlus hL hx

theorem lamMinus_map_le {L : Spin ≃ₗ[ℝ] Spin} (hL : L ∈ GLor) :
    Submodule.map (lamCMap (L : Spin →ₗ[ℝ] Spin)) LamMinus ≤ LamMinus := by
  rintro y ⟨x, hx, rfl⟩
  exact lamCMap_mem_lamMinus hL hx

/-! ## Orientation reversal exchanges the two sectors -/

/-- **Probe 2d.**  A `B_𝒮`-preserving automorphism with `det = -1` maps the self-dual sector
into the anti-self-dual one. -/
theorem lamCMap_lamPlus_to_lamMinus {R : Spin ≃ₗ[ℝ] Spin}
    (hB : ∀ x y, BS (R x) (R y) = BS x y)
    (hdet : LinearMap.det (R : Spin →ₗ[ℝ] Spin) = -1) {x : LamC} (hx : x ∈ LamPlus) :
    lamCMap (R : Spin →ₗ[ℝ] Spin) x ∈ LamMinus := by
  rw [Task27.mem_LamPlus_iff] at hx
  rw [Task27.mem_LamMinus_iff]
  rw [hodgeC_lamCMap_anticomm (hodge_anti_equivariant hB hdet), hx, map_smul]

/-- **Probe 2d.**  ... and the anti-self-dual sector into the self-dual one. -/
theorem lamCMap_lamMinus_to_lamPlus {R : Spin ≃ₗ[ℝ] Spin}
    (hB : ∀ x y, BS (R x) (R y) = BS x y)
    (hdet : LinearMap.det (R : Spin →ₗ[ℝ] Spin) = -1) {x : LamC} (hx : x ∈ LamMinus) :
    lamCMap (R : Spin →ₗ[ℝ] Spin) x ∈ LamPlus := by
  rw [Task27.mem_LamMinus_iff] at hx
  rw [Task27.mem_LamPlus_iff]
  rw [hodgeC_lamCMap_anticomm (hodge_anti_equivariant hB hdet), hx, map_neg, map_smul, neg_neg]

end Task28
