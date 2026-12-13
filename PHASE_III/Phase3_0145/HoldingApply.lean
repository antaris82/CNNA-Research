import Phase3_0139.PlaneSaturation
import Phase3_0145.ChannelStep
import Phase3_0143.TwoStepLabels

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_reflection
local notation "sc" => omegaHaarCompletion_scale
local notation "ad" => omegaHaarCompletion_add
local notation "subV" => omegaHaarCompletion_difference
local notation "fr" => r169Frame
local notation "lch" => p3daBinaryChild
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "y" => p3daBinaryMode
local notation "d3" => TreeN.succ (TreeN.succ TreeN.one)
local notation "d4" => TreeN.succ d3
local notation "d5" => TreeN.succ d4
local notation "cQ" => ((natCast d4 : QStar)*inv (natCast d5))
local notation "dQ" => ((natCast d3 : QStar)*inv (natCast d5))
local notation "c" => TreeR.ofQ cQ
local notation "d" => TreeR.ofQ dQ
local notation "gate" => (fun o => p3csW o [lch,lch])
local notation "U" => p3selTransport (-TreeZ.oneZ)

theorem p3ca_W_inv (o : Node) (x : H o) : gate o (gate o x) = x := by
  unfold p3csW
  simp only [omegaHaarCompletion_reflection_involution]

theorem p3ca_W_pair (o : Node) (x v : H o) : ip o (gate o x) (gate o v) = ip o x v := by
  unfold p3csW
  simp only [omegaHaarCompletion_reflection_pair]

theorem p3ca_c_ne : c ≠ 𝟘 := by
  intro h
  rw [← TreeR.ofQ_zero] at h
  have hc : ¬ (cQ = (𝟘 : QStar)) := by
    exact of_decide_eq_false (inst := LocalStar.decEqK _ _) rfl
  exact hc (TreeR.ofQ_injective h)

set_option maxRecDepth 3000 in
theorem p3ca_unit : d*d+c*c = 𝟙 := by
  rw [← TreeR.ofQ_mul, ← TreeR.ofQ_mul, ← TreeR.ofQ_add, ← TreeR.ofQ_one]
  apply congrArg TreeR.ofQ
  rw [mul_mul_mul_comm,mul_mul_mul_comm (natCast d4),← right_distrib]
  have h : (natCast d3*natCast d3 + natCast d4*natCast d4 : QStar) =
      natCast d5*natCast d5 := by
    exact of_decide_eq_true (inst := LocalStar.decEqK _ _) rfl
  rw [h,mul_mul_mul_comm,mul_inv_cancel' (Ne.symm (TOField.ne_of_lt
    (TOField.natCast_pos (TreeN.zero_lt_succ d4)))),mul_one]

theorem p3ca_W_incoming (o : Node) : gate o (y o []) = fr o (y o []) (y o [lch]) (-d) c := by
  rw [← TreeR.ofQ_neg]
  exact p3er_witness_forward o

theorem p3ca_W_held (o : Node) : gate o (y o [lch]) = fr o (y o []) (y o [lch]) c d := by
  let x := y o []
  let v := y o [lch]
  have hf : gate o x = fr o x v (-d) c := p3ca_W_incoming o
  have ho : ip o v x = 𝟘 := p3da_binary_mode_orth o [lch] [] (by intro h; cases h)
  have hu : ip o x x = 𝟙 := p3da_binary_mode_unit o []
  have hv : ip o v v = 𝟙 := p3da_binary_mode_unit o [lch]
  have hx : ip o (gate o v) x = c := by
    have hp := p3ca_W_pair o v (gate o x)
    rw [p3ca_W_inv,hf,r169Frame_pair_right,ho,hv,mul_zero,zero_add,mul_one] at hp
    exact hp
  have hxy : ip o (gate o v) (gate o x) = 𝟘 := (p3ca_W_pair o v x).trans ho
  rw [hf,r169Frame_pair_right,hx,neg_mul] at hxy
  have hh := CRing.neg_eq_of_add_eq_zero hxy
  rw [neg_neg,mul_comm d c] at hh
  have hy : ip o (gate o v) v = d := (TreeR.mul_left_cancel_of_ne p3ca_c_ne hh).symm
  apply p3er_frame_saturation o x v (gate o v) ⟨hu,hv,ho⟩
  · exact (p3ca_W_pair o v v).trans hv
  · exact hx
  · exact hy
  · rw [add_comm]
    exact p3ca_unit

theorem p3ca_U_frame (z : TreeZ) (a b : TreeR QStar) :
    U (oZ z) (fr (oZ z) (y (oZ z) []) (y (oZ z) [lch]) a b) =
      fr (oZ z) (y (oZ z) [lch]) (y (oZ z) [lch,lch]) a b := by
  have h0 := p3cs_mode_transport (oZ z) (-TreeZ.oneZ) [] [lch] (by rw [neg_neg]; rfl)
  have h1 := p3cs_mode_transport (oZ z) (-TreeZ.oneZ) [lch] [lch,lch] (by rw [neg_neg]; rfl)
  unfold r169Frame
  rw [p3sel_transport_add,p3sel_transport_scale,p3sel_transport_scale,h0,h1]

theorem p3ca_actual_h (z : TreeZ) :
    p3csStep z (y (oZ z) [lch]) =
      fr (oZ z) (y (oZ z) [lch]) (p3csEmitted z TreeN.zero) c d :=
  p3cs_charge_holding z _ _ _ ((congrArg (U (oZ z)) (p3ca_W_held (oZ z))).trans (p3ca_U_frame z c d))

theorem p3ca_actual_i (z : TreeZ) :
    p3csStep z (y (oZ z) []) =
      fr (oZ z) (y (oZ z) [lch]) (p3csEmitted z TreeN.zero) (-d) c :=
  p3cs_charge_holding z _ _ _ ((congrArg (U (oZ z)) (p3ca_W_incoming (oZ z))).trans (p3ca_U_frame z (-d) c))


theorem p3ca_eval_reverse (o : Node) (a : List OmegaHaarAnchorIndex) (x : H o) :
    p3cvEval o a (p3cvEval o a.reverse x) = x := by
  induction a generalizing x with
  | nil => rfl
  | cons h a ih =>
    rw [List.reverse_cons,p3cv_eval_append]
    change R o h (p3cvEval o a (p3cvEval o a.reverse (R o h x))) = x
    rw [ih,omegaHaarCompletion_reflection_involution]

def p3caBack (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  gate (oZ z) (p3selTransport (-(-TreeZ.oneZ)) (oZ z)
    (p3cvEval (oZ z) (p3cvLetters (oZ z) [lch,lch]).reverse x))

theorem p3ca_step_back (z : TreeZ) (x : H (oZ z)) : p3csStep z (p3caBack z x) = x := by
  unfold p3csStep p3caBack
  simp only [p3ca_W_inv,p3sel_transport_right_inverse]
  rw [← p3cv_eval_converter,p3ca_eval_reverse]

theorem p3ca_step_adj (z : TreeZ) (x v : H (oZ z)) :
    ip (oZ z) v (p3csStep z x) = ip (oZ z) (p3caBack z v) x := by
  calc
    _ = ip (oZ z) (p3csStep z (p3caBack z v)) (p3csStep z x) := by rw [p3ca_step_back]
    _ = _ := p3cs_step_pair z _ _

theorem p3ca_step_add (z : TreeZ) (x v : H (oZ z)) :
    p3csStep z (ad (oZ z) x v) = ad (oZ z) (p3csStep z x) (p3csStep z v) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [p3ca_step_adj,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    p3ca_step_adj,p3ca_step_adj]

theorem p3ca_step_scale (z : TreeZ) (k : TreeR QStar) (x : H (oZ z)) :
    p3csStep z (sc (oZ z) k x) = sc (oZ z) k (p3csStep z x) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [p3ca_step_adj,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    p3ca_step_adj]

def p3caBypassInput (z : TreeZ) : H (oZ z) :=
  fr (oZ z) (y (oZ z) []) (p3caBack z (y (oZ z) [])) 𝟙 (-c)

theorem p3ca_actual_two_step_bypass (z : TreeZ) :
    p3csStep z (p3csStep z (p3caBypassInput z)) =
      p3tbBypass (oZ z) (p3csEmitted z TreeN.zero) (p3csEmitted z TreeN.one) c :=
  p3tb_double_step_bypass (oZ z) (p3csStep z) (y (oZ z) [lch]) (y (oZ z) []) _
    (p3csEmitted z TreeN.zero) (p3csEmitted z TreeN.one) c d
    (p3ca_step_add z) (p3ca_step_scale z) (p3ca_actual_h z) (p3ca_actual_i z)
    (p3ca_step_back z _) (p3cs_actual_shift z TreeN.zero) p3ca_unit

theorem p3ca_actual_two_step_held (z : TreeZ) :
    p3csStep z (p3csStep z (y (oZ z) [lch])) =
      fr (oZ z) (y (oZ z) [lch])
        (p3tbHeldMark (oZ z) (p3csEmitted z TreeN.zero) (p3csEmitted z TreeN.one) c)
        (c*c) d :=
  p3tb_double_step_held (oZ z) (p3csStep z) _ _ _ c d
    (p3ca_step_add z) (p3ca_step_scale z) (p3ca_actual_h z) (p3cs_actual_shift z TreeN.zero)

theorem p3ca_actual_two_marks_orthogonal (z : TreeZ) :
    ip (oZ z)
      (p3tbHeldMark (oZ z) (p3csEmitted z TreeN.zero) (p3csEmitted z TreeN.one) c)
      (p3tbBypass (oZ z) (p3csEmitted z TreeN.zero) (p3csEmitted z TreeN.one) c) = 𝟘 :=
  p3tb_marks_orthogonal (oZ z) _ _ c (p3cs_emitted_unit z TreeN.zero)
    (p3cs_emitted_unit z TreeN.one) (p3cs_emitted_orthogonal z TreeN.one TreeN.zero (by intro h; cases h))


theorem p3ca_held_label_shift (z : TreeZ) (k : TreeN) :
    p3csStep z (p3csStep z (p3tbHeldMark (oZ z) (p3csEmitted z k) (p3csEmitted z (TreeN.succ k)) c)) =
      p3tbHeldMark (oZ z) (p3csEmitted z (TreeN.succ (TreeN.succ k)))
        (p3csEmitted z (TreeN.succ (TreeN.succ (TreeN.succ k)))) c := by
  unfold p3tbHeldMark
  simp only [p3tb_linear_frame (oZ z) (p3csStep z) _ _ _ _ (p3ca_step_add z) (p3ca_step_scale z),
    p3cs_actual_shift]

theorem p3ca_bypass_label_shift (z : TreeZ) (k : TreeN) :
    p3csStep z (p3csStep z (p3tbBypass (oZ z) (p3csEmitted z k) (p3csEmitted z (TreeN.succ k)) c)) =
      p3tbBypass (oZ z) (p3csEmitted z (TreeN.succ (TreeN.succ k)))
        (p3csEmitted z (TreeN.succ (TreeN.succ (TreeN.succ k)))) c := by
  unfold p3tbBypass
  simp only [p3tb_linear_frame (oZ z) (p3csStep z) _ _ _ _ (p3ca_step_add z) (p3ca_step_scale z),
    p3cs_actual_shift]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ca_W_inv
#print axioms LocalStar.Rootless.p3ca_W_pair
#print axioms LocalStar.Rootless.p3ca_c_ne
#print axioms LocalStar.Rootless.p3ca_unit
#print axioms LocalStar.Rootless.p3ca_W_incoming
#print axioms LocalStar.Rootless.p3ca_W_held
#print axioms LocalStar.Rootless.p3ca_U_frame
#print axioms LocalStar.Rootless.p3ca_actual_h
#print axioms LocalStar.Rootless.p3ca_actual_i
#print axioms LocalStar.Rootless.p3ca_eval_reverse
#print axioms LocalStar.Rootless.p3ca_step_back
#print axioms LocalStar.Rootless.p3ca_step_adj
#print axioms LocalStar.Rootless.p3ca_step_add
#print axioms LocalStar.Rootless.p3ca_step_scale
#print axioms LocalStar.Rootless.p3ca_actual_two_step_bypass
#print axioms LocalStar.Rootless.p3ca_actual_two_step_held
#print axioms LocalStar.Rootless.p3ca_actual_two_marks_orthogonal
#print axioms LocalStar.Rootless.p3ca_held_label_shift
#print axioms LocalStar.Rootless.p3ca_bypass_label_shift
