import Phase3_0143.ConcreteOutput
import Phase3_0141.HoldingInvariance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_rebase
local notation "Zc" => p3daBinaryChild
local notation "four" => TreeN.succ TreeN.one
local notation "halfR" => TreeR.ofQ (inv (r249P TreeN.zero))
local notation "sixN" => TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "sixR" => TreeR.ofQ (natCast sixN : QStar)

theorem p3eu_v_back_transport (g : Node) (z : TreeZ) :
    p3selTransport TreeZ.oneZ g (p3coV (.spine (z+TreeZ.oneZ)) g) = p3coV (.spine z) g := by
  unfold p3coV
  rw [p3sel_transport_covariant]
  have ht := p3es_root_transport TreeZ.oneZ g (.spine (z+TreeZ.oneZ))
  dsimp only at ht
  rw [ht]
  change P g ⟨.spine (((z+TreeZ.oneZ)+TreeZ.oneZ)+ -TreeZ.oneZ),four⟩
    (J (.spine ((z+TreeZ.oneZ)+ -TreeZ.oneZ)) g
      (p3daBinaryMode (.spine ((z+TreeZ.oneZ)+ -TreeZ.oneZ)) [])) =
    P g ⟨.spine (z+TreeZ.oneZ),four⟩ (J (.spine z) g (p3daBinaryMode (.spine z) []))
  have hc (t : TreeZ) : (t+TreeZ.oneZ)+ -TreeZ.oneZ = t := by
    rw [TreeZ.add_assoc', add_neg_cancel, add_zero]
  rw [hc (z+TreeZ.oneZ), hc z]

theorem p3eu_v_back_shadow (g : Node) (z : TreeZ) :
    P g (p3coQuaternary (.spine (z+TreeZ.oneZ)))
      (p3selTransport TreeZ.oneZ g (p3coV (.spine (z+TreeZ.oneZ)) g)) =
      sc g halfR (p3coV (.spine (z+TreeZ.oneZ)) g) := by
  rw [p3eu_v_back_transport]
  unfold p3coV
  have hn : OmegaHaarAnchorLE (p3coQuaternary (.spine (z+TreeZ.oneZ))) (p3coQuaternary (.spine z)) := by
    change OmegaHaarAnchorLE ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),four⟩ ⟨.spine (z+TreeZ.oneZ),four⟩
    exact p3dz_spine_step_order (z+TreeZ.oneZ) four
  rw [omegaHaarCompletion_reminimize_nested_down g _ _ hn]
  have hs := p3front_predecessor_global (.spine z) g four (TreeN.zero_le _)
  rw [← p3de_rebased_binary_mode (.spine z) g [Zc]] at hs
  exact hs

def p3euOutput (o g : Node) (x : H g) : H g :=
  p3outCorrected g (p3coQuaternary o) (p3coV o g) sixR x

theorem p3eu_concrete_output_idem (o g : Node) (x : H g) :
    p3euOutput o g (p3euOutput o g x) = p3euOutput o g x :=
  p3out_idem g _ _ x sixR (p3co_v_fixed o g) (p3co_v_normalized o g)

theorem p3eu_concrete_output_transport (g : Node) (z : TreeZ) (x : H g)
    (hx : p3euOutput (.spine (z+TreeZ.oneZ)) g x = x) :
    p3euOutput (.spine (z+TreeZ.oneZ)) g (p3selTransport (-TreeZ.oneZ) g x) = p3selTransport (-TreeZ.oneZ) g x := by
  let o : Node := .spine (z+TreeZ.oneZ)
  let q := p3coQuaternary o
  let v := p3coV o g
  have hq : P g q x = x := by
    calc
      _ = P g q (p3euOutput o g x) := congrArg (P g q) hx.symm
      _ = p3euOutput o g x := p3out_in_cut g q v x sixR (p3co_v_fixed o g)
      _ = _ := hx
  have hv : ip g v x = 𝟘 := by
    calc
      _ = ip g v (p3euOutput o g x) := congrArg (ip g v) hx.symm
      _ = _ := p3out_veto g q v x sixR (p3co_v_fixed o g) (p3co_v_normalized o g)
  have hn : OmegaHaarAnchorLE (r237TranslateAnchor (-(-TreeZ.oneZ)) q) q := by
    rw [neg_neg]
    change OmegaHaarAnchorLE ⟨.spine (((z+TreeZ.oneZ)+TreeZ.oneZ)+TreeZ.oneZ),four⟩
      ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),four⟩
    exact p3dz_spine_step_order _ _
  have hb : P g q (p3selTransport (-(-TreeZ.oneZ)) g v) = sc g halfR v := by
    rw [neg_neg]
    exact p3eu_v_back_shadow g z
  exact p3out_actual_transport g q v x sixR halfR (-TreeZ.oneZ) hn hb hq hv

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eu_v_back_transport
#print axioms LocalStar.Rootless.p3eu_v_back_shadow
#print axioms LocalStar.Rootless.p3eu_concrete_output_idem
#print axioms LocalStar.Rootless.p3eu_concrete_output_transport
