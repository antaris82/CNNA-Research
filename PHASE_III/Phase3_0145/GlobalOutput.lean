import Phase3_0145.RecordApply
import Phase3_0144.OutputTransport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "four" => TreeN.succ TreeN.one
local notation "six" => TreeN.succ (TreeN.succ four)
local notation "sixR" => TreeR.ofQ (natCast (TreeN.succ (TreeN.succ six)) : QStar)
local notation "emit" => ([lch,lch] : W)
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "y" => p3daBinaryMode
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : Node))
local notation "q" => (fun o : Node => cut o four emit)
local notation "b" => (fun o : Node => cut o TreeN.zero emit)
local notation "v" => (fun o : Node => P o (q o) (y o [lch]))
local notation "O" => (fun z : TreeZ => p3euOutput (OmegaNode.spine (z+TreeZ.oneZ)) (oZ z))

private theorem p3ev_diff_zero (o : Node) (x : H o) : subV o x (Z o) = x := by
  apply omegaHaarCompletion_pair_ext o
  intro u
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3ev_v_identity (z : TreeZ) : p3coV (.spine (z+TreeZ.oneZ)) (oZ z) = v (oZ z) := by
  unfold p3coV
  change P (oZ z) (q (oZ z)) (omegaHaarCompletion_rebase (.spine (z+TreeZ.oneZ)) (oZ z)
    (y (.spine (z+TreeZ.oneZ)) [])) = v (oZ z)
  exact congrArg (P (oZ z) (q (oZ z))) (p3de_binary_mode_reanchor (oZ z) [lch]).symm

theorem p3ev_output_eq (z : TreeZ) (x : H (oZ z)) :
    O z x = p3outCorrected (oZ z) (q (oZ z)) (v (oZ z)) sixR x := by
  unfold p3euOutput
  dsimp only
  rw [p3ev_v_identity]
  <;> rfl

theorem p3ev_output_char (z : TreeZ) (x : H (oZ z)) :
    O z x = x ↔ P (oZ z) (q (oZ z)) x = x ∧ ip (oZ z) (v (oZ z)) x = 𝟘 := by
  rw [p3ev_output_eq]
  have hv : P (oZ z) (q (oZ z)) (v (oZ z)) = v (oZ z) := omegaHaarCompletion_reminimize_idem _ _ _
  have hk : sixR * ip (oZ z) (v (oZ z)) (v (oZ z)) = 𝟙 := by
    rw [← p3ev_v_identity]
    exact p3co_v_normalized (.spine (z+TreeZ.oneZ)) (oZ z)
  constructor
  · intro h
    constructor
    · calc
        _ = P (oZ z) (q (oZ z)) (p3outCorrected (oZ z) (q (oZ z)) (v (oZ z)) sixR x) := congrArg (P (oZ z) (q (oZ z))) h.symm
        _ = _ := (p3out_in_cut _ _ _ _ _ hv).trans h
    · exact (congrArg (ip (oZ z) (v (oZ z))) h.symm).trans (p3out_veto _ _ _ _ _ hv hk)
  · intro h
    exact p3out_fixed _ _ _ _ _ h.1 h.2

theorem p3ev_side_dark (o : Node) (w : W) (x : H o)
    (hx : P o (cut o four (lch::w)) x = x) : P o (cut o TreeN.zero (rch::w)) x = Z o := by
  have hn : OmegaHaarAnchorLE (cut o TreeN.zero (rch::w)) (cut o four (rch::w)) :=
    ⟨TreeN.zero_le _, .origin⟩
  have hd := p3eu_front_siblings_disjoint o four w rch lch (Ne.symm p3pf_children_ne)
  calc
    _ = P o (cut o TreeN.zero (rch::w)) (P o (cut o four (rch::w)) x) :=
      (omegaHaarCompletion_reminimize_nested_down o _ _ hn x).symm
    _ = P o (cut o TreeN.zero (rch::w)) (P o (cut o four (rch::w)) (P o (cut o four (lch::w)) x)) := by rw [hx]
    _ = _ := by rw [omegaHaarCompletion_reminimize_disjoint_zero o _ _ x hd,omegaHaarCompletion_reminimize_zero]

theorem p3ev_shadow_step (o : Node) (w : W) (x : H o)
    (hx : P o (cut o four (lch::w)) x = x) (hy : ip o (y o w) x = 𝟘) :
    P o (cut o TreeN.zero w) x = P o (cut o TreeN.zero (lch::w)) x := by
  have hs := cnna_binary_shell_rank_one o w x
  rw [omegaHaarCompletion_pair_comm o x (y o w),hy,omegaHaarCompletion_scale_zero] at hs
  unfold cnnaBinaryShell at hs
  rw [p3ev_side_dark o w x hx,p3ev_diff_zero] at hs
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mp hs

theorem p3ev_output_shadow (o : Node) (x : H o)
    (hx : P o (q o) x = x) (hv : ip o (v o) x = 𝟘) :
    P o (r249Base o TreeN.zero) x = P o (b o) x := by
  have hh : ip o (y o [lch]) x = 𝟘 := by
    calc
      _ = ip o (v o) x := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hx]
      _ = _ := hv
  have hi : ip o (y o []) x = 𝟘 := by
    calc
      _ = ip o (P o (q o) (y o [])) x := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hx]
      _ = _ := by
        have hpre := p3front_predecessor_shadow o four (TreeN.zero_le _)
        dsimp only
        rw [hpre,omegaHaarCompletion_pair_scale_left,hv,mul_zero]
  have hn := p3eu_front_child_nested o four [lch] lch
  have hq : P o (cut o four [lch]) x = x := by
    calc
      _ = P o (cut o four [lch]) (P o (q o) x) := congrArg (P o (cut o four [lch])) hx.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up o _ _ hn x).trans hx
  exact (p3ev_shadow_step o [] x hq hi).trans (p3ev_shadow_step o [lch] x hx hh)

theorem p3ev_output_word_fixed (z : TreeZ) (x : H (oZ z)) (hx : O z x = x) :
    p3csW (oZ z) emit x = x := by
  have h := (p3ev_output_char z x).mp hx
  exact p3out_actual_five_fixed (oZ z) (b (oZ z)) (q (oZ z)) (r249Base (oZ z) TreeN.zero)
    (cut (oZ z) six emit) x ⟨TreeN.zero_le _,.origin⟩ ⟨TreeN.le_add four four,.origin⟩ h.1
    (p3ev_output_shadow (oZ z) x h.1 h.2)

theorem p3ev_packet_veto (o : Node) (x : H o) (hx : P3ppPacket o four emit x) :
    ip o (v o) x = 𝟘 := by
  have hq := p3cs_packet_cut o four emit x hx
  rw [omegaHaarCompletion_reminimize_selfAdjoint,hq]
  exact p3pp_packet_pair o four TreeN.one [lch] _ _ (p3cs_spine_ne TreeN.zero [lch])
    (p3pp_seed_packet o four [lch]) hx

theorem p3ev_line_preserves (z : TreeZ) (a x : H (oZ z))
    (ha : P3ppPacket (oZ z) four emit a) (hx : O z x = x) :
    O z (p3cvLine (oZ z) a x) = p3cvLine (oZ z) a x := by
  have h := (p3ev_output_char z x).mp hx
  have hq := p3cs_packet_cut (oZ z) four emit a ha
  have hv := p3ev_packet_veto (oZ z) a ha
  apply (p3ev_output_char z _).mpr
  unfold p3cvLine
  constructor
  · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hq,h.1]
  · rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hv,h.2,mul_zero,neg_zero,add_zero]

theorem p3ev_converter_preserves (z : TreeZ) (x : H (oZ z)) (hx : O z x = x) :
    O z (p3cvT (oZ z) emit x) = p3cvT (oZ z) emit x := by
  rw [p3cv_word_identified]
  exact p3ev_line_preserves z _ _ (p3pp_axis_B (oZ z) emit)
    (p3ev_line_preserves z _ _ (p3pp_axis_A (oZ z) emit) hx)

theorem p3ev_actual_output_invariant (z : TreeZ) (x : H (oZ z)) (hx : O z x = x) :
    O z (p3csStep z x) = p3csStep z x := by
  unfold p3csStep
  rw [p3ev_output_word_fixed z x hx]
  exact p3ev_converter_preserves z _ (p3eu_concrete_output_transport (oZ z) z x hx)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ev_v_identity
#print axioms LocalStar.Rootless.p3ev_output_eq
#print axioms LocalStar.Rootless.p3ev_output_char
#print axioms LocalStar.Rootless.p3ev_side_dark
#print axioms LocalStar.Rootless.p3ev_shadow_step
#print axioms LocalStar.Rootless.p3ev_output_shadow
#print axioms LocalStar.Rootless.p3ev_output_word_fixed
#print axioms LocalStar.Rootless.p3ev_packet_veto
#print axioms LocalStar.Rootless.p3ev_line_preserves
#print axioms LocalStar.Rootless.p3ev_converter_preserves
#print axioms LocalStar.Rootless.p3ev_actual_output_invariant
