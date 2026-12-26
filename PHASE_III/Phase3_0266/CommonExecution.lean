import Phase3_0266.ContactDistance
import Phase3_0154.ExteriorPackets
import Phase3_0008.LinearSeries
import Phase3_0218.CL216CompletionDynamics

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.SixArm (Site)

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "two" => (𝟙+𝟙 : F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N)

def Common (U : V p → V p) : Prop := ∀ x y, B p (U x) (U y) = B p x y

def Additive (U : V p → V p) : Prop := ∀ x y, U (A p x y) = A p (U x) (U y)

def EnergyPreserving (U : V p → V p) : Prop := ∀ x, E p (U x) = E p x

private theorem equal_of_distance (x y : V p) (h : E p (D p x y) = 𝟘) : x = y := by
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_zero_pinned]
    exact (omegaHaarCompletion_energy_zero_iff p _).mp h

private theorem zero_distance (x : V p) : E p (D p x x) = 𝟘 := by
    rw [(omegaHaarCompletion_difference_zero_iff p x x).mpr rfl]
    exact (omegaHaarCompletion_energy_zero_iff p _).mpr (omegaHaarCompletion_zero_pinned p)

theorem common_add (U : V p → V p) (hu : Common p U) : Additive p U := by
    unfold Common at hu
    intro x y
    apply equal_of_distance p
    have h : E p (D p (U (A p x y)) (A p (U x) (U y))) = E p (D p (A p x y) (A p x y)) := by
        simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,hu]
        simp only [add_neg_cancel,neg_zero,add_zero]
        rw [add_add_add_comm (B p x x) (B p y x),add_neg_cancel]
    exact h.trans (zero_distance p _)

theorem common_scale (U : V p → V p) (hu : Common p U) (r : F) (x : V p) :
    U (S p r x) = S p r (U x) := by
    unfold Common at hu
    apply equal_of_distance p
    have h : E p (D p (U (S p r x)) (S p r (U x))) = E p (D p (S p r x) (S p r x)) := by
        simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,hu]
        simp only [add_neg_cancel,neg_zero,mul_zero,add_zero]
    exact h.trans (zero_distance p _)

theorem common_zero (U : V p → V p) (hu : Common p U) : U (Z p) = Z p := by
    have h := common_scale p U hu 𝟘 (Z p)
    rwa [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h

theorem common_energy (U : V p → V p) (hu : Common p U) : EnergyPreserving p U := by
    intro x
    rw [← omegaHaarCompletion_pair_self,hu,omegaHaarCompletion_pair_self]

private theorem expansion_add (x y : V p) :
    E p (A p x y) = (E p x+E p y)+two*B p x y := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p y x,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self]
    let X := PE.var o
    let Y := PE.var (s o)
    let P := PE.var (s (s o))
    exact fast_sound (lookup [E p x,E p y,B p x y]) (show fastCheck
        ((X+P)+(P+Y)) ((X+Y)+(PE.one+PE.one)*P) = true from by decide +kernel)

private theorem two_ne : two ≠ 𝟘 := by
    have h : (𝟘 : QStar) < 𝟙+𝟙 := by decide +kernel
    have h' := ofQ_lt_ofQ h
    rw [ofQ_zero,ofQ_add,ofQ_one] at h'
    exact fun e => TreeR.lt_irrefl _ (e ▸ h')

theorem common_iff (U : V p → V p) : Common p U ↔ Additive p U ∧ EnergyPreserving p U := by
    constructor
    · intro hu
      exact ⟨common_add p U hu,common_energy p U hu⟩
    · rintro ⟨ha,he⟩ x y
      have h := he (A p x y)
      rw [ha,expansion_add,he,he,expansion_add] at h
      exact TreeR.mul_left_cancel_of_ne two_ne (CRing.add_left_cancel h)

theorem common_comp (U W : V p → V p) (hu : Common p U) (hw : Common p W) :
    Common p (fun x => U (W x)) := by
    intro x y
    exact (hu _ _).trans (hw _ _)

theorem primitive_word (w : List OmegaHaarAnchorIndex) : Common p (p3exRunCuts p w) := by
    intro x y
    change B p (p3psWord p w x) (p3psWord p w y) = _
    rw [p3ps_word_existing,p3ps_word_existing]
    exact p3dk_primitive_word_pair p _ x y

theorem primitive_eval (w : List OmegaHaarAnchorIndex) : Common p (r181ResponseEval p (p3dkPrimitiveWordExpr w)) :=
    p3dk_primitive_word_pair p w

theorem common_limit (U : TreeN → V p → V p) (W : V p → V p)
    (hu : ∀ n, Common p (U n)) (hw : ∀ x, OmegaHaarCompletionConverges p (fun n => U n x) (W x)) :
    Common p W := by
    apply (common_iff p W).mpr
    have hs (r : F) (x : V p) : W (S p r x) = S p r (W x) :=
        p3h_limit_scale p r _ _ _ _ (hw x) (hw (S p r x)) (fun n => common_scale p (U n) (hu n) r x)
    have hz : W (Z p) = Z p := by
        have h := hs 𝟘 (Z p)
        rwa [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
    constructor
    · intro x y
      exact p3h_limit_add p _ _ _ _ _ _ (hw x) (hw y) (hw (A p x y))
        (fun n => common_add p (U n) (hu n) x y)
    · intro x
      have h := CompletionDynamics.distance_limit p (fun n => U n x) (fun n => U n (Z p))
        (W x) (W (Z p)) (hw x) (hw (Z p))
      have hh : (fun n => r73HaarSqDist p (U n x) (U n (Z p))) = fun _ => r73HaarSqDist p x (Z p) := by
          funext n
          exact IsometricLimit.distance p (U n) (hu n) x (Z p)
      rw [hh] at h
      have hdist := TreeR.limit_unique h (omegaRealConverges_constant _)
      rw [hz] at hdist
      have ez (v : V p) : D p v (Z p) = v := by
          apply omegaHaarCompletion_pair_ext p
          intro y
          rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
      unfold r73HaarSqDist at hdist
      rw [ez,ez] at hdist
      exact hdist

theorem primitive_limit (w : TreeN → List OmegaHaarAnchorIndex) (W : V p → V p)
    (hw : ∀ x, OmegaHaarCompletionConverges p (fun n => p3exRunCuts p (w n) x) (W x)) :
    Common p W := common_limit p _ W (fun n => primitive_word p (w n)) hw

end CNNA.IntrinsicContact
