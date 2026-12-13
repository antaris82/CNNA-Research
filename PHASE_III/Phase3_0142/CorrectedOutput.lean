import Rootless_Global.G559HaarCommutatorSkew
import Phase3_0119.SelectionTransport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore

open CSR CRing TField TOField
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "inner" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference

def p3outCorrected (g : Node) (q : OmegaHaarAnchorIndex) (v : H g)
    (k : TreeR QStar) (x : H g) : H g :=
  subV g (P g q x) (sc g (k * inner g v x) v)

theorem p3out_veto (g : Node) (q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hv : P g q v = v) (hk : k * inner g v v = 𝟙) :
    inner g v (p3outCorrected g q v k x) = 𝟘 := by
  unfold p3outCorrected
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint, hv, mul_comm k (inner g v x),
    mul_assoc, hk, mul_one, add_neg_cancel]

theorem p3out_in_cut (g : Node) (q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hv : P g q v = v) :
    P g q (p3outCorrected g q v k x) = p3outCorrected g q v k x := by
  unfold p3outCorrected
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_scale, hv]

theorem p3out_fixed (g : Node) (q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hx : P g q x = x) (hz : inner g v x = 𝟘) :
    p3outCorrected g q v k x = x := by
  unfold p3outCorrected omegaHaarCompletion_difference
  rw [hx, hz, mul_zero, omegaHaarCompletion_scale_zero]
  change omegaHaarCompletion_add g x (omegaHaarCompletion_neg g
    (omegaHaarCompletion_zero g)) = x
  have h0 := omegaHaarCompletion_add_neg_cancel g (omegaHaarCompletion_zero g)
  rw [omegaHaarCompletion_zero_add] at h0
  rw [h0, omegaHaarCompletion_add_zero]

theorem p3out_idem (g : Node) (q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hv : P g q v = v) (hk : k * inner g v v = 𝟙) :
    p3outCorrected g q v k (p3outCorrected g q v k x) = p3outCorrected g q v k x :=
  p3out_fixed g q v _ k (p3out_in_cut g q v x k hv) (p3out_veto g q v x k hv hk)

theorem p3out_symm (g : Node) (q : OmegaHaarAnchorIndex) (v x y : H g)
    (k : TreeR QStar) :
    inner g (p3outCorrected g q v k x) y = inner g x (p3outCorrected g q v k y) := by
  unfold p3outCorrected
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_comm g x v,
    mul_assoc, mul_assoc, mul_comm (inner g v x) (inner g v y)]

theorem p3out_energy (g : Node) (q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hv : P g q v = v) (hk : k * inner g v v = 𝟙) :
    inner g x (p3outCorrected g q v k x) =
      omegaHaarCompletion_energy g (p3outCorrected g q v k x) := by
  rw [← omegaHaarCompletion_pair_self, p3out_symm, p3out_idem g q v x k hv hk]


def p3outDetector (g : Node) (b q : OmegaHaarAnchorIndex) (v : H g)
    (k : TreeR QStar) (x : H g) : H g :=
  subV g (p3outCorrected g q v k x) (P g b x)

theorem p3out_contains_binary (g : Node) (b q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hb : OmegaHaarAnchorLE b q)
    (hv : P g b v = omegaHaarCompletion_zero g) :
    p3outCorrected g q v k (P g b x) = P g b x := by
  apply p3out_fixed g q v _ k (omegaHaarCompletion_reminimize_nested_up g b q hb x)
  rw [← omegaHaarCompletion_reminimize_selfAdjoint, hv, omegaHaarCompletion_pair_zero_left]

theorem p3out_binary_absorbs (g : Node) (b q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hb : OmegaHaarAnchorLE b q)
    (hv : P g b v = omegaHaarCompletion_zero g) :
    P g b (p3outCorrected g q v k x) = P g b x := by
  apply omegaHaarCompletion_pair_ext g
  intro z
  rw [← omegaHaarCompletion_reminimize_selfAdjoint, ← p3out_symm,
    p3out_contains_binary g b q v z k hb hv, omegaHaarCompletion_reminimize_selfAdjoint]

theorem p3out_detector_symm (g : Node) (b q : OmegaHaarAnchorIndex) (v x y : H g)
    (k : TreeR QStar) :
    inner g (p3outDetector g b q v k x) y = inner g x (p3outDetector g b q v k y) := by
  unfold p3outDetector
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    p3out_symm, omegaHaarCompletion_reminimize_selfAdjoint]

theorem p3out_detector_dark (g : Node) (b q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hb : OmegaHaarAnchorLE b q)
    (hv : P g b v = omegaHaarCompletion_zero g) :
    P g b (p3outDetector g b q v k x) = omegaHaarCompletion_zero g := by
  unfold p3outDetector
  rw [omegaHaarCompletion_reminimize_difference, p3out_binary_absorbs g b q v x k hb hv,
    omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff g _ _).2 rfl

theorem p3out_detector_idem (g : Node) (b q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hb : OmegaHaarAnchorLE b q) (hbv : P g b v = omegaHaarCompletion_zero g)
    (hqv : P g q v = v) (hk : k * inner g v v = 𝟙) :
    p3outDetector g b q v k (p3outDetector g b q v k x) = p3outDetector g b q v k x := by
  let e := p3outDetector g b q v k x
  have heq : P g q e = e := by
    unfold e p3outDetector
    rw [omegaHaarCompletion_reminimize_difference, p3out_in_cut g q v x k hqv,
      omegaHaarCompletion_reminimize_nested_up g b q hb]
  have hev : inner g v e = 𝟘 := by
    unfold e p3outDetector
    rw [omegaHaarCompletion_pair_difference_right, p3out_veto g q v x k hqv hk,
      ← omegaHaarCompletion_reminimize_selfAdjoint, hbv, omegaHaarCompletion_pair_zero_left,
      neg_zero, add_zero]
  have heb := p3out_detector_dark g b q v x k hb hbv
  change subV g (p3outCorrected g q v k e) (P g b e) = e
  rw [p3out_fixed g q v e k heq hev, show P g b e = omegaHaarCompletion_zero g from heb]
  apply omegaHaarCompletion_pair_ext g
  intro z
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
    neg_zero, add_zero]

theorem p3out_detector_energy (g : Node) (b q : OmegaHaarAnchorIndex) (v x : H g)
    (k : TreeR QStar) (hb : OmegaHaarAnchorLE b q) (hbv : P g b v = omegaHaarCompletion_zero g)
    (hqv : P g q v = v) (hk : k * inner g v v = 𝟙) :
    inner g x (p3outDetector g b q v k x) =
      omegaHaarCompletion_energy g (p3outDetector g b q v k x) := by
  rw [← omegaHaarCompletion_pair_self, p3out_detector_symm,
    p3out_detector_idem g b q v x k hb hbv hqv hk]


theorem p3out_actual_transport (g : Node) (q : OmegaHaarAnchorIndex) (v x : H g)
    (k s : TreeR QStar) (t : TreeZ)
    (hNest : OmegaHaarAnchorLE (r237TranslateAnchor (-t) q) q)
    (hBack : P g q (p3selTransport (-t) g v) = sc g s v)
    (hx : P g q x = x) (hVeto : inner g v x = 𝟘) :
    p3outCorrected g q v k (p3selTransport t g x) = p3selTransport t g x := by
  apply p3out_fixed
  · have h := p3sel_transport_covariant t g q x
    rw [hx] at h
    calc
      P g q (p3selTransport t g x) =
          P g q (P g (r237TranslateAnchor (-t) q) (p3selTransport t g x)) :=
        congrArg (P g q) h
      _ = P g (r237TranslateAnchor (-t) q) (p3selTransport t g x) :=
        omegaHaarCompletion_reminimize_nested_up g _ _ hNest _
      _ = p3selTransport t g x := h.symm
  · have h := p3sel_transport_pair t g (p3selTransport (-t) g v) x
    rw [p3sel_transport_right_inverse] at h
    calc
      inner g v (p3selTransport t g x) = inner g (p3selTransport (-t) g v) x := h
      _ = inner g (P g q (p3selTransport (-t) g v)) x := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint, hx]
      _ = 𝟘 := by rw [hBack, omegaHaarCompletion_pair_scale_left, hVeto, mul_zero]

theorem p3out_axis_step (g : Node) (q : OmegaHaarAnchorIndex) (v u x : H g)
    (k a : TreeR QStar)
    (hu : P g q u = u) (hv : inner g v u = 𝟘)
    (hx : P g q x = x) (hVeto : inner g v x = 𝟘) :
    p3outCorrected g q v k (subV g x (sc g a u)) = subV g x (sc g a u) := by
  apply p3out_fixed
  · rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, hx, hu]
  · rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
      hv, hVeto, mul_zero, neg_zero, add_zero]


local notation "R" => omegaHaarCompletion_reflection

theorem p3out_actual_five_fixed (g : Node) (b q a d : OmegaHaarAnchorIndex) (x : H g)
    (hb : OmegaHaarAnchorLE b q) (hd : OmegaHaarAnchorLE q d)
    (hx : P g q x = x) (hShadow : P g a x = P g b x) :
    R g d (R g a (R g d (R g a (R g d x)))) = x := by
  have hd0 : P g d x = x := by
    calc
      _ = P g d (P g q x) := congrArg (P g d) hx.symm
      _ = x := (omegaHaarCompletion_reminimize_nested_up g q d hd x).trans hx
  have hbd : OmegaHaarAnchorLE b d := omegaHaarAnchorLE_trans _ _ _ hb hd
  have hd1 : P g d (R g a x) = R g a x := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale,
      hShadow, omegaHaarCompletion_reminimize_nested_up g b d hbd, hd0]
  have h0 := r234_reflection_fixed g d x hd0
  have h1 := r234_reflection_fixed g d (R g a x) hd1
  rw [h0, h1, omegaHaarCompletion_reflection_involution, h0]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3out_veto
#print axioms LocalStar.Rootless.p3out_in_cut
#print axioms LocalStar.Rootless.p3out_fixed
#print axioms LocalStar.Rootless.p3out_idem
#print axioms LocalStar.Rootless.p3out_symm
#print axioms LocalStar.Rootless.p3out_energy

#print axioms LocalStar.Rootless.p3out_contains_binary
#print axioms LocalStar.Rootless.p3out_binary_absorbs
#print axioms LocalStar.Rootless.p3out_detector_symm
#print axioms LocalStar.Rootless.p3out_detector_dark
#print axioms LocalStar.Rootless.p3out_detector_idem
#print axioms LocalStar.Rootless.p3out_detector_energy

#print axioms LocalStar.Rootless.p3out_actual_transport
#print axioms LocalStar.Rootless.p3out_axis_step

#print axioms LocalStar.Rootless.p3out_actual_five_fixed
