import Phase3_0271.D3RealAngleModulus
import Phase3_0271.D3PhaseParameter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.PhaseParameter CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.RealAngle CNNA.PaperEWaiting.RealAngleModulus
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.RealPhaseCuts

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 2048
set_option maxHeartbeats 50000

def cut (v : F) : F := H*normalizedAngle v
def reflect (v : F) : F := 𝟙+ -cut v

theorem actual_inside (j : Child (r248Arity o)) (k : TreeN) : Inside (qconst (C k)) := by
  have hn := phase_unit_actual j k
  obtain ⟨a,b,_,_⟩ := CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX k,phaseY k) hn
  unfold Inside
  rw [eval_const]
  change -(𝟙:F)≤phaseX k ∧ phaseX k≤𝟙
  have z := TreeR.neg_le_neg b
  rw [neg_neg] at z
  exact ⟨z,a⟩

private theorem half_lt_iff (x y : F) : H*x<H*y ↔ x<y := by
  constructor
  · intro h
    have u:=TreeR.add_lt_add_right (H*x) h
    have v:=TreeR.add_lt_add_right (H*y) h
    rw [add_comm (H*y) (H*x)] at u
    have z:=TreeR.lt_trans u v
    rwa [← right_distrib,← right_distrib,c109_half_double,one_mul,one_mul] at z
  · exact TreeR.mul_lt_mul_of_pos_left c109_half_pos

private theorem neglt {a b : F} (h : a<b) : -b< -a := by
  have t:=TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z:=TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem comp_lt_iff (x y : F) : (𝟙:F)+ -x<𝟙+ -y ↔ y<x := by
  constructor
  · intro h
    have u:=TreeR.add_lt_add_right (-𝟙:F) h
    rw [add_right_comm,add_neg_cancel,zero_add,add_right_comm,add_neg_cancel,zero_add] at u
    have v:=neglt u
    rwa [neg_neg,neg_neg] at v
  · intro h
    have z:=TreeR.add_lt_add_right 𝟙 (neglt h)
    rwa [add_comm (-x),add_comm (-y)] at z

theorem cut_range (v : F) : 𝟘≤cut v ∧ cut v≤H := by
  have h:=normalizedAngle_range v
  unfold cut
  have h1:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h.1
  have h2:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h.2
  rw [mul_zero] at h1
  rw [mul_one] at h2
  exact ⟨h1,h2⟩

theorem on_negative_half (j : Child (r248Arity o)) (k : TreeN) (h : ¬ 𝟘<Y k) (v : F)
    (hv : -(𝟙:F)≤v ∧ v≤𝟙) :
    (D k<cut v ↔ v<ofQ (C k)) ∧ (cut v<D k ↔ ofQ (C k)<v) := by
  have hc:=actual_inside j k
  have hi : -(𝟙:F)≤ofQ (C k) ∧ ofQ (C k)≤𝟙 := by
    unfold Inside at hc
    rwa [eval_const] at hc
  have he:=agrees (qconst (C k)) hc
  rw [eval_const] at he
  rw [negative_half k h,← he]
  unfold cut
  exact ⟨(half_lt_iff _ _).trans (angle_strict_iff v _ hv hi),
    (half_lt_iff _ _).trans (angle_strict_iff _ v hi hv)⟩

theorem on_positive_half (j : Child (r248Arity o)) (k : TreeN) (h : 𝟘<Y k) (v : F)
    (hv : -(𝟙:F)≤v ∧ v≤𝟙) :
    (reflect v<D k ↔ v<ofQ (C k)) ∧ (D k<reflect v ↔ ofQ (C k)<v) := by
  have hc:=actual_inside j k
  have hi : -(𝟙:F)≤ofQ (C k) ∧ ofQ (C k)≤𝟙 := by
    unfold Inside at hc
    rwa [eval_const] at hc
  have he:=agrees (qconst (C k)) hc
  rw [eval_const] at he
  rw [positive_half k h,← he]
  unfold reflect cut
  exact ⟨(comp_lt_iff _ _).trans ((half_lt_iff _ _).trans (angle_strict_iff v _ hv hi)),
    (comp_lt_iff _ _).trans ((half_lt_iff _ _).trans (angle_strict_iff _ v hi hv))⟩

end CNNA.PaperEWaiting.RealPhaseCuts
