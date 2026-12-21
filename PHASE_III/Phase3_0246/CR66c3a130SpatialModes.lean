import Phase3_0246.CR66c3a130DynamicsCore
import Phase3_0220.CL218StarCompression
import Phase3_0212.SiblingInteraction
import DimensionFoundation.TransverseBasis
import Rootless_Global.G212ObserverGreenMetric
import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ResponseDynamics
open Energy StarCompression

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero

def contrast (k : TreeN) (c : Child (TreeN.succ k) → QStar) : Child (r248Arity k) → QStar :=
    ChildModule.lincomb c (ChildModule.tv UnitChild.only (TreeN.succ k))

theorem contrast_balanced (k : TreeN) (c : Child (TreeN.succ k) → QStar) :
    sumL (Child.enum (r248Arity k)) (contrast k c) = 𝟘 := by
    rw [← FTree.sumC_eq_sumL]
    exact ChildModule.lincomb_inS c (ChildModule.tv_inS UnitChild.only (TreeN.succ k))

theorem chart_faithful (p : N) (k : TreeN) (c : Child (TreeN.succ k) → QStar)
    (hz : ffMCSiblingChart p k (Child.enum (r248Arity k)) (contrast k c) = Z p) : ∀ j, c j = 𝟘 := by
    apply ChildModule.tv_indep (c := UnitChild.only) c
    funext j
    have h := c103_actual_chart_zero_row p k (Child.enum (r248Arity k)) (Child.nodup_enum _) (contrast k c)
        j (Child.mem_enum _ _) hz
    rw [contrast_balanced] at h
    have t := congrArg (fun y : QStar => inv (r249P k) * y) h
    rw [← mul_assoc,inv_mul_cancel' (show r249P k ≠ 𝟘 from omegaNoteArity_ne_zero (TreeN.succ k)),one_mul,mul_zero] at t
    exact t

theorem chart_spans (p : N) (k : TreeN) (f : Child (r248Arity k) → QStar) :
    ∃ c : Child (TreeN.succ k) → QStar, ffMCSiblingChart p k (Child.enum (r248Arity k)) f = ffMCSiblingChart p k (Child.enum (r248Arity k)) (contrast k c) := by
    have hs : ChildModule.InS (ChildModule.projS f) :=
        ChildModule.projS_inS (TreeN.zero_lt_succ _) f
    have ht := ChildModule.tv_span (c := UnitChild.only) (bp := TreeN.succ k)
        (ChildModule.projS f) hs
    refine ⟨fun j => (ChildModule.projS f) (Child.shift UnitChild.only j), ?_⟩
    unfold contrast
    refine Eq.trans ?_ (congrArg (ffMCSiblingChart p k (Child.enum (r248Arity k))) ht)
    let t := -(inv (natCast (K := QStar) (r248Arity k)) * ChildModule.coordSum f)
    have h : ChildModule.projS f = fun j => f j + t := by
        funext j
        change f j + -(_ * (𝟙 : QStar)) = _
        rw [mul_one]
    change ffMCSiblingChart p k (Child.enum (r248Arity k)) f = ffMCSiblingChart p k (Child.enum (r248Arity k)) (ChildModule.projS f)
    rw [h,c103_chart_translate,c103_full_collective_zero,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]

def grouped (p : N) (k m : TreeN) (x : H p) :=
    D p (P p (r249Base p k) (star p k m x)) (star p k m (P p (r249Base p k) x))

theorem grouped_skew (p : N) (k m : TreeN) :
    OmegaHaarSkewOperator p (grouped p k m) := by
    intro x y
    unfold grouped
    rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_reminimize_selfAdjoint,star_pair,star_pair,
        omegaHaarCompletion_reminimize_selfAdjoint]
    exact (CRing.neg_sub' _ _).symm

theorem grouped_first (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : Child (r248Arity k) → F) : grouped p k m (visible p k f) = detail p k m f := by
    unfold grouped detail
    rw [compression p k m hkm,visible_fixed]

theorem grouped_frequency (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : Child (r248Arity k) → F) :
    stiffness p (grouped p k m) (visible p k f) =
        S p (ofQ (gain k m)*(𝟙 + -ofQ (gain k m))) (visible p k f) := by
    unfold stiffness
    rw [grouped_first p k m hkm]
    apply omegaHaarCompletion_pair_ext p
    intro y
    unfold grouped
    rw [detail_zero p k m hkm,star_detail,omegaHaarCompletion_reminimize_scale,
        compression p k m hkm,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,star_pair p k m y (Z p) |>.symm,
        omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,← neg_mul,neg_sub',
        ← mul_assoc,mul_comm (𝟙 + -ofQ (gain k m))]

theorem transverse_modes (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (c : Child (TreeN.succ k) → QStar) :
    let x := ffMCSiblingChart p k (Child.enum (r248Arity k)) (contrast k c)
    stiffness p (grouped p k m) x = S p (ofQ (gain k m)*(𝟙 + -ofQ (gain k m))) x ∧
        (x = Z p → ∀ j, c j = 𝟘) :=
    ⟨grouped_frequency p k m hkm (fun j => ofQ (contrast k c j)),chart_faithful p k c⟩

theorem order_stiffness_nonzero (p : N) (k : TreeN) (hk : TreeN.PathLT TreeN.zero k)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    stiffness p (ffEWSiblingGenBracket p k i j) (ffMCSibV p k j) ≠ Z p := by
    have hs : OmegaHaarSkewOperator p (ffEWSiblingGenBracket p k i j) :=
        omegaHaarSkewOperator_bracket p _ _
            (omegaHaarSkewOperator_commutator p _ _) (omegaHaarSkewOperator_commutator p _ _)
    intro he
    exact ff_ew_sibling_bracket_nonzero p k hk i j h ((stiffness_zero_iff p _ hs _).mp he)

def greenChart (p a : N) (U : N → H p) : Prop :=
    ∀ x y, B p (U x) (U y) = ofQ (omegaGreenUnitColumn a x y)

theorem green_pair_distance (p a : N) (U : N → H p) (hu : greenChart p a U)
    (x y : N) :
    omegaHaarCompletion_energy p (D p (U x) (U y)) = ofQ (natCast (K := QStar) (omegaComputedDistance x y)) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (U y) (U x),hu,hu,hu,
        omegaGreen_recovers_terminal_distance a x y, ofQ_add,ofQ_add,ofQ_neg,ofQ_add,
        neg_sub',add_assoc,add_left_comm (-(ofQ (omegaGreenUnitColumn a x y))),
        ← add_assoc,neg_add]

theorem green_midpoint (p a : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (h : F) (U V : N → H p) (hu : greenChart p a U)
    (hs : ∀ x, midpoint p K h (U x) (V x)) :
    greenChart p a V ∧ ∀ x y, omegaHaarCompletion_energy p (D p (V x) (V y)) =
        ofQ (natCast (K := QStar) (omegaComputedDistance x y)) := by
    have hv : greenChart p a V := fun x y =>
        (midpoint_pair p K hk h _ _ _ _ (hs x) (hs y)).trans (hu x y)
    exact ⟨hv,green_pair_distance p a V hv⟩

end LocalStar.Rootless.ResponseDynamics
