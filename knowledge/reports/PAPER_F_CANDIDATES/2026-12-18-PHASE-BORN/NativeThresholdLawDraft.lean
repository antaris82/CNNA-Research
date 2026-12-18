import NativeHalfMissDraft
import NativeCoupledReadDraft
import NativeSiblingPositiveDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFSibling CNNA.PaperFOutletLimit
open CNNA.PaperFBeatDenominator CNNA.PaperFEventWindow CNNA.PaperFSharpThreshold
open CNNA.PaperFHalfMiss CNNA.PaperFCoupledRead CNNA.PaperFPhaseComparison
open CNNA.PaperFSiblingPositive
namespace CNNA.PaperFThresholdLaw

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "J" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "P" => r240Powers
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half

theorem reached_iff_below (f : TreeN → F) (L : F) (hf : ConvergesTo f L)
    (hs : ∀ n, f n < L) (t : F) : Reached f t ↔ t < L := by
  constructor
  · rintro ⟨n,hn⟩
    exact TreeR.lt_of_le_of_lt hn (hs n)
  · intro ht
    obtain ⟨B,hB⟩ := eventual_strict f t L ht hf
    exact ⟨B,TreeR.le_of_lt (hB B (TreeN.le_refl B))⟩

theorem same_threshold_witness (p : N) (b : TreeN) :
    ∃ x : C, r173RotationUnit x ∧ ∀ t : F,
      (Reached (readout p b x false) t ↔ t < H) ∧ (Reached (readout p b x true) t ↔ t < H) := by
  obtain ⟨x,hx,hl,hr,hs,_⟩ := sibling_half_miss b
  refine ⟨x,hx,?_⟩
  intro t
  rw [(readout_sums p b x hx).1,(readout_sums p b x hx).2]
  exact ⟨reached_iff_below _ _ hl (fun n => (hs n).1) t,
    reached_iff_below _ _ hr (fun n => (hs n).2) t⟩

def ExactlyOne (l r : Prop) : Prop := (l ∨ r) ∧ ¬ (l ∧ r)

theorem no_equal_threshold (p : N) (b : TreeN) :
    ∃ x : C, r173RotationUnit x ∧ ∀ t : F,
      ¬ ExactlyOne (Reached (readout p b x false) t) (Reached (readout p b x true) t) := by
  obtain ⟨x,hx,hh⟩ := same_threshold_witness p b
  refine ⟨x,hx,?_⟩
  intro t
  rw [(hh t).1,(hh t).2]
  rintro ⟨h,hno⟩
  have ht := h.elim id id
  exact hno ⟨ht,ht⟩

theorem strict_harmonic (b : TreeN) (z v : C) (hz : r173RotationUnit z)
    (hy : RApart z.2 𝟘) (hv : MomentSpec (R b) z v)
    (a : C) (ha : r173RotationUnit a) :
    (M a v).2 < 𝟙 ∧ -(M a v).2 < 𝟙 := by
  obtain ⟨x,c,hx,he,hc,_,hs⟩ := balanced_initial b z v hz hv
  have hu : r173RotationUnit (csq x) := r173Rotation_mul_unit _ _ hx hx
  let w := M a (J (csq x))
  have hw : r173RotationUnit w := r173Rotation_mul_unit _ _ ha (r173Rotation_inv_unit _ hu)
  have heq : M a v = M (creal c) w := by
    unfold w
    rw [r173Rotation_mul_comm (creal c),← he,r173Rotation_mul_assoc,
      ← r173Rotation_mul_assoc (J (csq x)),r173Rotation_mul_comm (J (csq x)),
      r173Rotation_mul_inv _ hu,r173Rotation_mul_comm U,r173Rotation_mul_one]
  have hb := (unit_coord_bounds w hw).2.2
  have hp (t : F) (ht : t ≤ 𝟙) : c*t < 𝟙 := by
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc) ht
    rw [mul_one] at hh
    exact TreeR.lt_of_le_of_lt hh (hs hy)
  rw [heq,creal_scale]
  change c*w.2 < 𝟙 ∧ -(c*w.2) < 𝟙
  rw [← mul_neg]
  exact ⟨hp w.2 hb.1,hp (-w.2) hb.2⟩

theorem remainder_identity (b : TreeN) (x z v : C) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) (n : TreeN) :
    (M (csq x) (outletFiniteMoment (R b) z n)).2 =
      (M (csq x) v).2 + -(cl104Pow (R b) n * (M (M (csq x) (P (csq z) n)) v).2) := by
  obtain ⟨hr,hr1⟩ := native_outlet_survival_interval b
  rw [outlet_finite_moment_closed _ _ _ _ (TreeR.le_of_lt hr) hr1 hz hv,
    ← r173Rotation_mul_assoc,mul_sub,r173Rotation_mul_one,power_mul,power_real,
    r173Rotation_mul_comm (M (csq x) v),r173Rotation_mul_assoc,
    ← r173Rotation_mul_assoc (P (csq z) n),r173Rotation_mul_comm (P (csq z) n),
    creal_scale]
  rfl

private theorem finite_lt (a t y : F) (ha : 𝟘 < a) (ht : -t < 𝟙) :
    (𝟙 + -a + (y + -(a*t)))*H < (𝟙+y)*H := by
  have hh := TreeR.mul_lt_mul_of_pos_left ha ht
  rw [mul_one,mul_neg] at hh
  have hk := TreeR.add_lt_add_right (-a) hh
  rw [add_neg_cancel,add_comm] at hk
  have he := TreeR.add_lt_add_right (𝟙+y) hk
  rw [zero_add,add_comm,← add_add_add_comm] at he
  have hq := TreeR.mul_lt_mul_of_pos_left c109_half_pos he
  rw [mul_comm H,mul_comm H] at hq
  exact hq

theorem strict_prefix (b : TreeN) (x z v : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z)
    (hy : RApart z.2 𝟘) (hv : MomentSpec (R b) z v) (n : TreeN) :
    leftSum b x z n < leftEffect x v ∧ rightSum b x z n < (𝟙 + -(M (csq x) v).2)*H := by
  have htail : 𝟘 < cl104Pow (R b) n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons d n ih =>
      cases d
      exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih
  have hu := r173Rotation_mul_unit _ _ (r173Rotation_mul_unit _ _ hx hx)
    (power_unit _ (r173Rotation_mul_unit _ _ hz hz) n)
  obtain ⟨h₁,h₂⟩ := strict_harmonic b z v hz hy hv (M (csq x) (P (csq z) n)) hu
  obtain ⟨hl,hr,_⟩ := outlet_register_prefix (R b) x z n
  unfold leftSum rightSum
  rw [hl,hr,remainder_identity b x z v hz hv n]
  refine ⟨finite_lt _ _ _ htail h₂,?_⟩
  rw [neg_add,← mul_neg]
  exact finite_lt _ _ _ htail (by rw [neg_neg]; exact h₁)

theorem complementary_threshold_law (p : N) (b : TreeN) (x v : C) (hx : r173RotationUnit x)
    (hv : MomentSpec (R b) (siblingPhase b) v) (t : F) :
    (Reached (readout p b x false) t ↔ t < leftEffect x v) ∧
    (Reached (readout p b x true) (𝟙 + -t) ↔ leftEffect x v < t) := by
  have hz := siblingPhase_unit b
  obtain ⟨hl,hr⟩ := fixed_register_limit b x _ v hz hv
  have hh := strict_prefix b x _ v hx hz (Or.inr (siblingPhase_positive b)) hv
  rw [(readout_sums p b x hx).1,(readout_sums p b x hx).2]
  refine ⟨reached_iff_below _ _ hl (fun n => (hh n).1) t,?_⟩
  rw [reached_iff_below _ _ hr (fun n => (hh n).2)]
  have he : (𝟙+ -(M (csq x) v).2)*H = 𝟙 + -leftEffect x v := by
    have hsum : leftEffect x v + (𝟙+ -(M (csq x) v).2)*H = 𝟙 := by
      rw [leftEffect,← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,one_mul,c109_half_double]
    calc
      _ = (leftEffect x v + (𝟙+ -(M (csq x) v).2)*H) + -leftEffect x v := by
        rw [add_comm (leftEffect x v),add_assoc,add_neg_cancel,add_zero]
      _ = _ := by rw [hsum]
  rw [he,TreeR.lt_def,TreeR.lt_def,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]

theorem one_iff_apart (p : N) (b : TreeN) (x v : C) (hx : r173RotationUnit x)
    (hv : MomentSpec (R b) (siblingPhase b) v) (t : F) :
    ExactlyOne (Reached (readout p b x false) t) (Reached (readout p b x true) (𝟙 + -t)) ↔
      RApart t (leftEffect x v) := by
  obtain ⟨hl,hr⟩ := complementary_threshold_law p b x v hx hv t
  rw [ExactlyOne,hl,hr]
  exact ⟨fun h => h.1,fun h => ⟨h,fun hn => TreeR.lt_irrefl _ (TreeR.lt_trans hn.1 hn.2)⟩⟩

theorem at_tie (p : N) (b : TreeN) (x v : C) (hx : r173RotationUnit x)
    (hv : MomentSpec (R b) (siblingPhase b) v) :
    ¬ Reached (readout p b x false) (leftEffect x v) ∧
    ¬ Reached (readout p b x true) (𝟙 + -leftEffect x v) := by
  obtain ⟨hl,hr⟩ := complementary_threshold_law p b x v hx hv (leftEffect x v)
  rw [hl,hr]
  exact ⟨TreeR.lt_irrefl _,TreeR.lt_irrefl _⟩

end CNNA.PaperFThresholdLaw
