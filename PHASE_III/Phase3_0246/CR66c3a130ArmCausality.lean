import Phase3_0246.CR66c3a130Precision
import Phase3_0244.CL205ArmRotation
import Phase3_0246.CR66c3a130GeometryBridge
import Phase3_0246.CR66c3a130ConeTime
import Phase3_0246.CR66c3a130HistoryDynamics
import Phase3_0246.CR66c3a130SpatialModes

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics
open Energy ResponseCone

local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => R174Vector
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Neg" => omegaHaarCompletion_neg
local notation "zeroV" => omegaHaarCompletion_zero

theorem arm_stiffness (p : N) (g : FFLateralSite) (hg : g.arity = o) (u : H p) :
    stiffness p (armTurn p g hg) u = r174PlaneProjection p (X p g i) (X p g o) u := by
    rw [arm_turn_eq,plane_stiffness p _ _ (arm_frame p g)]

theorem arm_step (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    midpoint p (armTurn p g hg) 𝟙 (X p g o) (X p g i) := by
    have hu : stiffness p (armTurn p g hg) (X p g o) = X p g o := by
        rw [arm_turn_eq]
        apply plane_stiffness_fixed p _ _ (arm_frame p g)
        refine ⟨𝟘,𝟙,?_⟩
        rw [r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
            omegaHaarCompletion_zero_add]
    have h := unit_stiffness_step p _ (arm_turn_skew p g hg) _ hu
    change midpoint p _ _ _ (armTurn p g hg (X p g o)) at h
    rw [show armTurn p g hg (X p g o) = X p g i from h_arm_boost_clock p g hg] at h
    exact h

theorem arm_return (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    armTurn p g hg (X p g i) = Neg p (X p g o) := by
    rw [arm_turn_eq,r175SimpleAction,r169Frame,(arm_frame p g).1,
        omegaHaarCompletion_pair_comm p _ (X p g o),(arm_frame p g).2.2,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,r177Scale_negOne]

def signedSquare (p : N) (F : R175Frame p) (x : H p) :=
    r176TwistedPair p (r165ProjectorReflection p (axisProjector p F)) x x

theorem signed_first (p : N) (F : R175Frame p) :
    signedSquare p F F.a = 𝟙 := by
    have h : axisProjector p F F.a = F.a := by
        rw [axisProjector,F.ab.1,omegaHaarCompletion_scale_one]
    rw [signedSquare,r176TwistedPair,r177Reflection_image p _ _ h,F.ab.1]

theorem signed_second (p : N) (F : R175Frame p) :
    signedSquare p F F.b = -𝟙 := by
    have h : axisProjector p F F.b = zeroV p := by
        rw [axisProjector,F.ab.2.2,omegaHaarCompletion_scale_zero]
    rw [signedSquare,r176TwistedPair,r177Reflection_kernel p _ _ h,
        omegaHaarCompletion_pair_neg_right,F.ab.2.1]

theorem arm_interval_flip (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    let F := hArmFrame p g
    let K := armTurn p g hg
    let u := X p g o
    midpoint p K 𝟙 u (K u) ∧
    omegaHaarCompletion_energy p (K u) = omegaHaarCompletion_energy p u ∧
    hamiltonian p K (K u) (K (K u)) = hamiltonian p K u (K u) ∧
    signedSquare p F u = 𝟙 ∧ signedSquare p F (K u) = -𝟙 ∧
    signedSquare p F (K u) ≠ signedSquare p F u := by
    dsimp only
    have h : armTurn p g hg (X p g o) = X p g i := h_arm_boost_clock p g hg
    have st := arm_step p g hg
    have he := midpoint_energy p _ (arm_turn_skew p g hg) _ _ _ st
    have h₀ : signedSquare p (hArmFrame p g) (X p g o) = 𝟙 := signed_first p _
    have h₁ : signedSquare p (hArmFrame p g) (X p g i) = -𝟙 := signed_second p _
    rw [h]
    refine ⟨st,he.1,?_,h₀,h₁,?_⟩
    · rw [← h]
      exact (midpoint_energy p _ (arm_turn_skew p g hg) _ _ _
        (show midpoint p _ _ _ _ from h.symm ▸ st)).2
    · rw [h₁,h₀]
      intro hh
      exact TreeR.zero_ne_one (r166Real_eq_neg_zero _ hh.symm).symm

theorem projection_rigidity (p : N) (T : R165Endo p) (ht : R165SelfAdjoint p T)
    (x : H p) (hi : T (T x) = T x) (h : B p x (T x) = B p x x) : T x = x := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,ht x (T x),hi,ht x x,h,add_neg_cancel]

open Precision ListOps in
theorem projection_ne_dual (p : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (hlt : TreeN.PathLT b d) (c : Child (r248Arity b)) (v : R248Word b)
    (T : R165Endo p) (ht : R165SelfAdjoint p T) (hi : ∀ x, T (T x) = T x) :
    T (profile b p d hd c v) ≠ dual b p (profile b p d hd c) v := by
    intro he
    have hh : B p (profile b p d hd c v) (T (profile b p d hd c v)) =
        B p (profile b p d hd c v) (profile b p d hd c v) := by
        rw [he,native_dual,profile_gram,show gram b v v = 𝟙 from gram_desc b v [],
            pt_self,ofQ_one,one_mul,mul_one]
    exact no_modal_column b p d hd hlt c v 𝟙 (by
        rw [omegaHaarCompletion_scale_one,← he]
        exact projection_rigidity p T ht _ (hi _) hh)

open Precision in
theorem arm_stiffness_ne_dual (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (b d : TreeN) (hd : TreeN.PathLE b d) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (v : R248Word b) :
    stiffness p (armTurn p g hg) (profile b p d hd c v) ≠ dual b p (profile b p d hd c) v := by
    apply projection_ne_dual p b d hd hlt c v _ (stiffness_self p _ (arm_turn_skew p g hg))
    intro x
    rw [arm_stiffness,arm_stiffness]
    unfold r174PlaneProjection
    obtain ⟨h₁,h₂⟩ := r174Frame_coord p _ _ (arm_frame p g) (B p x (X p g i)) (B p x (X p g o))
    rw [h₁,h₂]

theorem arm_four (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    let K := armTurn p g hg
    let x := X p g o
    K (K (K (K x))) = x := by
    dsimp only
    rw [show armTurn p g hg (X p g o) = X p g i from h_arm_boost_clock p g hg,
        arm_return,← r177Scale_negOne,omegaHaarSkewOperator_scale p _ (arm_turn_skew p g hg),
        omegaHaarSkewOperator_scale p _ (arm_turn_skew p g hg),
        show armTurn p g hg (X p g o) = X p g i from h_arm_boost_clock p g hg,arm_return,
        ← r177Scale_negOne,omegaHaarCompletion_scale_mul,neg_mul,one_mul,neg_neg,
        omegaHaarCompletion_scale_one]

theorem no_strict_timestamp (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (t : H p → R175Scalar) :
    ¬ (∀ x y, B p x x = 𝟙 → midpoint p (armTurn p g hg) 𝟙 x y → t x < t y) := by
    intro h
    let K := armTurn p g hg
    let x := X p g o
    have h₀ : midpoint p K 𝟙 x (K x) := by
        unfold K x
        rw [show armTurn p g hg (X p g o) = X p g i from h_arm_boost_clock p g hg]
        exact arm_step p g hg
    have h₁ := midpoint_velocity p K (arm_turn_skew p g hg) _ _ _ h₀
    have h₂ := midpoint_velocity p K (arm_turn_skew p g hg) _ _ _ h₁
    have h₃ := midpoint_velocity p K (arm_turn_skew p g hg) _ _ _ h₂
    have b₀ : B p x x = 𝟙 := ff_o6_lateral_unit p g o
    have b₁ := (midpoint_pair p K (arm_turn_skew p g hg) _ _ _ _ _ h₀ h₀).trans b₀
    have b₂ := (midpoint_pair p K (arm_turn_skew p g hg) _ _ _ _ _ h₁ h₁).trans b₁
    have b₃ := (midpoint_pair p K (arm_turn_skew p g hg) _ _ _ _ _ h₂ h₂).trans b₂
    have ht := TreeR.lt_trans (h _ _ b₀ h₀) (TreeR.lt_trans (h _ _ b₁ h₁)
        (TreeR.lt_trans (h _ _ b₂ h₂) (h _ _ b₃ h₃)))
    rw [show K (K (K (K x))) = x from arm_four p g hg] at ht
    exact TreeR.not_lt_of_le (TreeR.le_refl _) ht

end LocalStar.Rootless.ResponseDynamics
