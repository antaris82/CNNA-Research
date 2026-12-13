import Phase3_0100.GlobalCommutant
import Phase3_0128.SpineExhaustion
import Phase3_0133.ThresholdReach
import Phase3_0148.DirectedAperture
import Phase3_0130.ArityCofinality

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "four" => TreeN.succ TreeN.one

def p3apHidden (g v : N) (b : TreeN) : H g :=
  r163EdgeUnit g (v,r248Arity b)

theorem p3ap_hidden_unit (g v : N) (b : TreeN) :
    ip g (p3apHidden g v b) (p3apHidden g v b) = 𝟙 :=
  r163EdgeUnit_pair_self g _

theorem p3ap_hidden_all_anchors (g v u : N) (b : TreeN) :
    P g ⟨u,b⟩ (p3apHidden g v b) = Z g := by
  unfold p3apHidden
  apply p3dr_omitted_edge_unit
  intro n
  exact p3ef_label_omitted _ _ (TreeN.lt_irrefl _) n

theorem p3ap_hidden_orthogonal (g v u : N) (b : TreeN) (x : H g)
    (hx : P g ⟨u,b⟩ x = x) : ip g (p3apHidden g v b) x = 𝟘 := by
  calc
    _ = ip g (p3apHidden g v b) (P g ⟨u,b⟩ x) := congrArg (ip g (p3apHidden g v b)) hx.symm
    _ = ip g (P g ⟨u,b⟩ (p3apHidden g v b)) x :=
      (omegaHaarCompletion_reminimize_selfAdjoint g _ _ _).symm
    _ = _ := by rw [p3ap_hidden_all_anchors,omegaHaarCompletion_pair_zero_left]

def p3apThresholdNode (j : TreeZ) (b : TreeN) : N :=
  .side j (r248Arity b) (TreeN.succ_ne_zero _) []

def p3apThresholdMode (g : N) (j : TreeZ) (b : TreeN) : H g :=
  p3cxEtaAt g ⟨p3apThresholdNode j b,TreeN.zero⟩ [p3daBinaryChild]

theorem p3ap_threshold_unit (g : N) (j : TreeZ) (b : TreeN) :
    ip g (p3apThresholdMode g j b) (p3apThresholdMode g j b) = 𝟙 :=
  p3cx_eta_at_root_unit g _ _

theorem p3ap_threshold_dark (g : N) (z j : TreeZ) (b : TreeN) :
    P g ⟨.spine z,b⟩ (p3apThresholdMode g j b) = Z g := by
  apply p3ek_threshold_zero g z j b (r248Arity b) (TreeN.succ_ne_zero _)
  · intro h
    exact TreeN.lt_irrefl _ h.2
  · exact p3cx_eta_at_fixed g _ _

theorem p3ap_threshold_recovered (g : N) (z j : TreeZ) (b : TreeN) (hz : TreeZ.LE z j) :
    P g ⟨.spine z,TreeN.succ b⟩ (p3apThresholdMode g j b) = p3apThresholdMode g j b := by
  apply p3ek_threshold_fixed g z j (TreeN.succ b) (r248Arity b) (TreeN.succ_ne_zero _) hz
  · exact TreeN.lt_succ_self _
  · exact p3cx_eta_at_fixed g _ _

theorem p3ap_aperture_in_cut (z : TreeZ) (x : H (.spine z))
    (hx : p3dapAperture z x) : P (.spine z) ⟨.spine z,four⟩ x = x := by
  rcases hx with ⟨a,b,y,hy,rfl⟩
  have hf (w : R248Word TreeN.zero) :
      P (.spine z) ⟨.spine z,four⟩ (p3daBinaryMode (.spine z) w) = p3daBinaryMode (.spine z) w := by
    have hb := p3da_binary_mode_fixed (.spine z) w
    calc
      _ = P (.spine z) ⟨.spine z,four⟩ (P (.spine z) ⟨.spine z,TreeN.zero⟩ (p3daBinaryMode (.spine z) w)) := congrArg (P (.spine z) ⟨.spine z,four⟩) hb.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up (.spine z) _ _ (p3dot_same_root_arity (.spine z) TreeN.zero four (TreeN.zero_le _)) _).trans hb
  have hn : OmegaHaarAnchorLE (r249Deep (.spine z) TreeN.zero four [p3daBinaryChild,p3daBinaryChild]) ⟨.spine z,four⟩ := by
    change OmegaHaarAnchorLE ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),four⟩ ⟨.spine z,four⟩
    exact omegaHaarAnchorLE_trans _ _ _ (p3dz_spine_step_order (z+TreeZ.oneZ) four) (p3dz_spine_step_order z four)
  have hy' : P (.spine z) ⟨.spine z,four⟩ y = y := by
    calc
      _ = P (.spine z) ⟨.spine z,four⟩ (P (.spine z) (r249Deep (.spine z) TreeN.zero four [p3daBinaryChild,p3daBinaryChild]) y) := congrArg (P (.spine z) ⟨.spine z,four⟩) hy.1.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up (.spine z) _ _ hn y).trans hy.1
  unfold p3dapCell
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,hf [p3daBinaryChild],hf [],hy']

theorem p3ap_aperture_global_dark (g v : N) (z : TreeZ) (x : H (.spine z))
    (hx : p3dapAperture z x) :
    ip g (p3apHidden g v four) (omegaHaarCompletion_rebase (.spine z) g x) = 𝟘 := by
  apply p3ap_hidden_orthogonal g v (.spine z) four
  rw [← omegaHaarCompletion_reminimize_rebase,p3ap_aperture_in_cut z x hx]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ap_hidden_unit
#print axioms LocalStar.Rootless.p3ap_hidden_all_anchors
#print axioms LocalStar.Rootless.p3ap_hidden_orthogonal
#print axioms LocalStar.Rootless.p3ap_threshold_unit
#print axioms LocalStar.Rootless.p3ap_threshold_dark
#print axioms LocalStar.Rootless.p3ap_threshold_recovered
#print axioms LocalStar.Rootless.p3ap_aperture_in_cut
#print axioms LocalStar.Rootless.p3ap_aperture_global_dark
