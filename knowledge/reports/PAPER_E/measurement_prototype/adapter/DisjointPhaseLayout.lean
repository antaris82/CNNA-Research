import AdapterTrace
import TwinMirror

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
open CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.TwinMirror

namespace CNNA.DotDisjointPhaseLayout

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "o" => TreeN.zero
local notation "Q" => quarter

def aux (p : N) (e : Child (r248Arity width)) := mode p leftSite.g.first e o
def ready (p : N) := A p (aux p cg) (aux p ch)
def armed (p : N) := D p (aux p cg) (aux p ch)
def receipt (p : N) := A p (aux p ci) (aux p cj)

private theorem aux_self (p : N) (e : Child (r248Arity width)) : B p (aux p e) (aux p e)=𝟙 :=
    (ff_buffer_arm_gram p leftSite.g.first.node width e).1 o
private theorem aux_orth (p : N) (e f : Child (r248Arity width)) (h : e ≠ f) :
    B p (aux p e) (aux p f)=𝟘 :=
    ff_buffer_arms_orthogonal p leftSite.g.first.node width e f h o o

theorem aux_gram (p : N) :
    B p (ready p) (ready p)=𝟙+𝟙 ∧
    B p (armed p) (armed p)=𝟙+𝟙 ∧
    B p (receipt p) (receipt p)=𝟙+𝟙 ∧
    B p (receipt p) (armed p)=𝟘 ∧
    B p (armed p) (ready p)=𝟘 ∧
    B p (receipt p) (ready p)=𝟘 := by
    simp only [ready,armed,receipt,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      aux_self,aux_orth p cg ch (by decide +kernel),aux_orth p ch cg (by decide +kernel),
      aux_orth p ci cj (by decide +kernel),aux_orth p cj ci (by decide +kernel),
      aux_orth p ci cg (by decide +kernel),aux_orth p ci ch (by decide +kernel),
      aux_orth p cj cg (by decide +kernel),aux_orth p cj ch (by decide +kernel),
      zero_add,add_zero,neg_zero,neg_neg,add_neg_cancel,true_and]

private theorem ready_other_mode (p : N) (e : Child (r248Arity width))
    (h₁ : cg ≠ e) (h₂ : ch ≠ e) (j : TreeN) :
    B p (ready p) (mode p leftSite.g.first e j) = 𝟘 := by
    unfold ready aux
    have ha : B p (mode p leftSite.g.first cg o) (mode p leftSite.g.first e j) = 𝟘 :=
      ff_buffer_arms_orthogonal p leftSite.g.first.node width cg e h₁ o j
    have hb : B p (mode p leftSite.g.first ch o) (mode p leftSite.g.first e j) = 𝟘 :=
      ff_buffer_arms_orthogonal p leftSite.g.first.node width ch e h₂ o j
    rw [omegaHaarCompletion_pair_add_left,ha,hb,zero_add]

theorem ready_cell_dark (p : N) (j : TreeZ) : cell p leftSite (ready p) j=czero := by
    unfold cell probe right left
    rw [CSR.add_zero]
    exact Prod.ext (ready_other_mode p ce (by decide +kernel) (by decide +kernel) _)
        (ready_other_mode p cf (by decide +kernel) (by decide +kernel) _)

theorem ready_recR_dark (p : N) : B p (ready p) (recR p leftSite)=𝟘 :=
    ready_other_mode p ca (by decide +kernel) (by decide +kernel) o
theorem ready_recL_dark (p : N) : B p (ready p) (recL p leftSite)=𝟘 :=
    ready_other_mode p cc (by decide +kernel) (by decide +kernel) o

theorem quiet_ready_fixed {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (j k : TreeZ) :
    recordStep p leftSite T j k (ready p)=ready p := by
    unfold recordStep tap tapR tapL
    rw [fixed_dark h _ (ready_cell_dark p)]
    have hr : B p (ready p) (right p leftSite j) = 𝟘 :=
      congrArg Prod.fst (ready_cell_dark p j)
    have hl := congrArg Prod.snd (ready_cell_dark p k)
    change B p (ready p) (left p leftSite (k+𝟘)) = 𝟘 at hl
    rw [CSR.add_zero] at hl
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ Q hr (ready_recR_dark p),
        r174AmbientRotation_fixed_of_orthogonal p _ _ _ Q hl (ready_recL_dark p)]
    unfold ffPairedLateralStep
    have h₁ := ff_lateral_limit_off_bank p leftSite.g.first false (ready p) (fun n =>
        ⟨(omegaHaarCompletion_pair_comm _ _ _).trans (ready_other_mode p ca (by decide +kernel) (by decide +kernel) n),
          (omegaHaarCompletion_pair_comm _ _ _).trans (ready_other_mode p cb (by decide +kernel) (by decide +kernel) n)⟩)
    have h₂ := ff_lateral_limit_off_bank p leftSite.g.second false (ready p) (fun n =>
        ⟨(omegaHaarCompletion_pair_comm _ _ _).trans (ready_other_mode p cc (by decide +kernel) (by decide +kernel) n),
          (omegaHaarCompletion_pair_comm _ _ _).trans (ready_other_mode p cd (by decide +kernel) (by decide +kernel) n)⟩)
    rw [h₁,h₂]

def release (p : N) (x : H p) := ffDRPDelayCell p (armed p) (receipt p) x

theorem release_pair (p : N) (x y : H p) : B p (release p x) (release p y)=B p x y := by
    obtain ⟨_,ha,hr,ho,_,_⟩ := aux_gram p
    exact ff_drp_delay_cell_pair p _ _ x y ha hr ho

theorem release_action (p : N) (a b c : F) :
    release p (A p (S p a (ready p)) (A p (S p b (armed p)) (S p c (receipt p)))) =
        A p (S p a (ready p)) (A p (S p b (receipt p)) (S p c (armed p))) := by
    obtain ⟨_,ha,hr,ho,hs,ht⟩ := aux_gram p
    exact ff_drp_delay_cell_action p _ _ _ a b c ha hr ho hs ht

theorem release_ready_fixed (p : N) : release p (ready p) = ready p := by
    have hh := release_action p 𝟙 𝟘 𝟘
    simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_add_zero] at hh
    exact hh

def combined (p : N) (T : H p → H p) (j k : TreeZ) (x : H p) :=
    release p (recordStep p leftSite T j k x)

theorem combined_pair {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (x y : H p) :
    B p (combined p T j k x) (combined p T j k y)=B p x y := by
    unfold combined
    rw [release_pair,recordStep_pair p leftSite T j k (native_pair h hz hv)]

theorem combined_no_input {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (j k : TreeZ) :
    combined p T j k (ready p)=ready p := by
    unfold combined
    rw [quiet_ready_fixed h,release_ready_fixed]

theorem combined_retains_ready_overlap {p : N} {z v : r173RotationCoord} {T R : H p → H p}
    (h : Native p leftSite z v T R) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
    (j k : TreeZ) (u : H p) (hu : B p (ready p) u=𝟘) :
    B p (ready p) (combined p T j k (A p (ready p) u)) = 𝟙+𝟙 := by
    have hh := CNNA.DotReadyReleaseAdapter.same_ready_overlap p (combined p T j k)
        (combined_pair h hz hv j k) (ready p) u (combined_no_input h j k) hu
    rw [← omegaHaarCompletion_pair_self,(aux_gram p).1] at hh
    exact hh

end CNNA.DotDisjointPhaseLayout
