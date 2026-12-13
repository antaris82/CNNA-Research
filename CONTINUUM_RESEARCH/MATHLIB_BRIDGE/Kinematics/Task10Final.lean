import Kinematics.CompatibilityImports
import Kinematics.Task10Base
import Kinematics.Task10Causal
import Kinematics.Task10Affine
import Kinematics.Task10Hyperbolic
import Kinematics.Task10Shell
import Kinematics.Task10Bivector
import Kinematics.Task10Lie
import Kinematics.Task10LieCompare
import Kinematics.Task10Hodge
import Kinematics.Task10Audit

/-!
# Task 10, Part J : the packaged branch closure

This file packages the four requested branches (plus the optional fifth) as single closure
theorems, and prints the axiom dependencies of the central Task-10 results.

Every statement below is a consequence of the Task-9 endpoint

`(𝒮, ∘, 1, tr, N_𝒮, B_𝒮, 𝒞_𝒮, G_L)`

together with, for `J5` only, one **discrete** extra datum (an orientation, realised by the
frame volume form `volS`; see `Task10Hodge.lean`).
-/

noncomputable section

namespace Task10

open Task9

/-! ## J1 : the affine / Poincaré branch -/

/-- **J1.**  `(𝒮,+)` and `G_L` produce a faithful affine action of `G_P = 𝒮 ⋊ G_L`, whose
construction is independent of the choice of origin, and `G_P` is (afterwards) isomorphic to
the proper orthochronous Poincaré group. -/
theorem J1_affine_branch :
    (∀ x : Spin, pact 1 x = x) ∧
    (∀ g h : GP, ∀ x : Spin, pact (g * h) x = pact g (pact h x)) ∧
    (∀ g : GP, (∀ x : Spin, pact g x = x) → g = 1) ∧
    (∀ (a : Spin) (g : GP) (x : Spin),
      pact (SemidirectProduct.inl (Multiplicative.ofAdd a) * g
        * (SemidirectProduct.inl (Multiplicative.ofAdd a))⁻¹) x = a + pact g (x - a)) ∧
    Nonempty (GP ≃* PoincarePlus) :=
  ⟨pact_one, pact_mul, fun _ h => pact_faithful h, pact_conj_translate,
    gp_standard_identification⟩

/-! ## J2 : the causal branch -/

/-- **J2.**  The Task-9 cone and the additive carrier alone produce a partial order which is
invariant under `G_L` and under the whole affine group `G_P`, together with the three
intrinsic classes and their invariance. -/
theorem J2_causal_branch :
    (∀ x : Spin, x ≼ₛ x) ∧
    (∀ x y z : Spin, x ≼ₛ y → y ≼ₛ z → x ≼ₛ z) ∧
    (∀ x y : Spin, x ≼ₛ y → y ≼ₛ x → x = y) ∧
    (∀ F : Spin ≃ₗ[ℝ] Spin, F ∈ GLor → ∀ x y : Spin, (x ≼ₛ y ↔ F x ≼ₛ F y)) ∧
    (∀ g : GP, ∀ x y : Spin, (x ≼ₛ y ↔ pact g x ≼ₛ pact g y)) ∧
    (∀ x y : Spin,
      (RelClassPos x y ∨ RelClassZero x y ∨ RelClassNeg x y) ∧
      ¬(RelClassPos x y ∧ RelClassZero x y) ∧
      ¬(RelClassPos x y ∧ RelClassNeg x y) ∧
      ¬(RelClassZero x y ∧ RelClassNeg x y)) :=
  ⟨CLe_refl, fun _ _ _ h₁ h₂ => CLe_trans h₁ h₂, fun _ _ h₁ h₂ => CLe_antisymm h₁ h₂,
    fun _ hF => CLe_GLor hF, CLe_poincare, relClass_trichotomy⟩

/-! ## J3 : the unit future shell -/

/-- **J3.**  `N_𝒮` and `𝒞_𝒮` alone produce the unit future shell `ℋ`; `G_L` preserves it and
acts transitively on it, the shell is the orbit of the unit, the stabilizer of the unit is
exactly the intrinsic spatial rotation subgroup, and `-B_𝒮` is positive definite on the
`B_𝒮`-orthogonal complement of a shell point (the algebraic tangent-space statement).
Moreover the Task-1/Task-3 rapidity reappears inside this geometry. -/
theorem J3_shell_branch :
    (∀ F : Spin ≃ₗ[ℝ] Spin, F ∈ GLor → ∀ x : Spin, (x ∈ Shell ↔ F x ∈ Shell)) ∧
    (∀ x y : Spin, x ∈ Shell → y ∈ Shell → ∃ F : Spin ≃ₗ[ℝ] Spin, F ∈ GLor ∧ F x = y) ∧
    Shell = {x : Spin | ∃ F : Spin ≃ₗ[ℝ] Spin, F ∈ GLor ∧ F sOne = x} ∧
    (∀ F : Spin ≃ₗ[ℝ] Spin, (F ∈ GLor ∧ F sOne = sOne)
      ↔ ∃ R : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), R ∈ RotV ∧ F = rotToSpin R) ∧
    (∀ x : Spin, x ∈ Shell → ∀ y : Spin, BS x y = 0 → y ≠ 0 → 0 < -NS y) ∧
    (∀ eta1 eta2 : ℝ, BS (rapidityPoint eta1) (rapidityPoint eta2) = Real.cosh (eta1 - eta2)) ∧
    (∀ eta1 eta2 : ℝ,
      boostFun (rapidityPoint eta1) (rapidityPoint eta2) = rapidityPoint (eta1 + eta2)) :=
  ⟨fun _ hF => GLor_shell hF, fun _ _ hx hy => shell_transitive hx hy, shell_eq_orbit,
    stabOne_iff, fun _ hx _ hy hy0 => tangent_neg_definite hx hy hy0, BS_rapidityPoint,
    boost_rapidityPoint⟩

/-! ## J4 : the bivector / Lie branch -/

/-- **J4.**  `(𝒮, B_𝒮)` alone produces the exterior square `Λ²𝒮`, the intrinsic skew algebra
`𝔤_B` (closed under the commutator), the canonical isomorphism `Λ²𝒮 ≅ 𝔤_B`, and — only
afterwards — the standard identification with the matrix Lorentz Lie algebra. -/
theorem J4_lie_branch :
    Module.finrank ℝ (⋀[ℝ]^2 Spin) = 6 ∧
    Module.finrank ℝ gB = 6 ∧
    (∀ u v x y : Spin, BS (Kend u v x) y + BS x (Kend u v y) = 0) ∧
    (∀ A B : Module.End ℝ Spin, A ∈ gB → B ∈ gB → A * B - B * A ∈ gB) ∧
    Function.Bijective Phi ∧
    Nonempty ((⋀[ℝ]^2 Spin) ≃ₗ[ℝ] gB) ∧
    Nonempty (gB ≃ₗ[ℝ] so13Mat) :=
  ⟨finrank_extPow2, finrank_gB, Kend_skew, fun _ _ hA hB => gB_bracket_mem hA hB,
    ⟨Phi_injective, Phi_surjective⟩, ⟨bivectorEquivSkew⟩, ⟨gBEquivSo13⟩⟩

/-! ## J5 : the optional Hodge branch -/

/-- **J5.**  With the single extra *discrete* datum of an orientation (realised by the frame
volume form `volS`), `Λ²𝒮` carries a Hodge operator: it satisfies the defining identity, it
is the unique operator doing so, and it squares to `-1`. -/
theorem J5_hodge_branch :
    (∀ u v x y : Spin, volPair u v (hodgeStar (wedge x y)) = -BS (Kend x y u) v) ∧
    (∀ T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin),
      (∀ u v x y : Spin, volPair u v (T (wedge x y)) = -BS (Kend x y u) v) → T = hodgeStar) ∧
    (∀ z : ⋀[ℝ]^2 Spin, hodgeStar (hodgeStar z) = -z) :=
  ⟨hodgeStar_char, hodgeStar_unique, hodgeStar_star⟩

/-! ## Axiom reports for the central Task-10 theorems -/

#print axioms J1_affine_branch
#print axioms J2_causal_branch
#print axioms J3_shell_branch
#print axioms J4_lie_branch
#print axioms J5_hodge_branch
#print axioms gpMulEquivPoincare
#print axioms causalPartialOrder
#print axioms shell_eq_orbit
#print axioms bivectorEquivSkew
#print axioms gBEquivSo13
#print axioms hodgeStar_star

end Task10
