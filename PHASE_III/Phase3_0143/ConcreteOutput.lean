import Phase3_0142.FrontShadow
import Phase3_0142.CorrectedOutput
import Phase3_0130.ArityCofinality
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_rebase
local notation "Zc" => p3daBinaryChild
local notation "arity4" => TreeN.succ TreeN.one
local notation "sixN" => TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "sixR" => TreeR.ofQ (natCast sixN : QStar)

def p3coBinary (o : Node) : OmegaHaarAnchorIndex := r249Deep o TreeN.zero TreeN.zero [Zc]
def p3coQuaternary (o : Node) : OmegaHaarAnchorIndex := r249Deep o TreeN.zero arity4 [Zc]
def p3coV (o g : Node) : H g := P g (p3coQuaternary o) (J o g (p3daBinaryMode o []))

theorem p3co_nested (o : Node) : OmegaHaarAnchorLE (p3coBinary o) (p3coQuaternary o) := by
  unfold p3coBinary p3coQuaternary
  exact p3dot_same_root_arity _ _ _ (TreeN.zero_le _)

theorem p3co_v_fixed (o g : Node) : P g (p3coQuaternary o) (p3coV o g) = p3coV o g := by
  unfold p3coV
  exact omegaHaarCompletion_reminimize_idem g _ _

theorem p3co_v_dark (o g : Node) : P g (p3coBinary o) (p3coV o g) = omegaHaarCompletion_zero g := by
  unfold p3coV
  rw [omegaHaarCompletion_reminimize_nested_down g _ _ (p3co_nested o), ← omegaHaarCompletion_reminimize_rebase]
  have h := p3da_binary_project_above o [] Zc []
  change P o (p3coBinary o) (p3daBinaryMode o []) = omegaHaarCompletion_zero o at h
  rw [h, r252_rebase_zero]

theorem p3co_v_profile (o g : Node) :
    p3coV o g = J o g (r249Profile o TreeN.zero arity4 (TreeN.zero_le _) [Zc]) := by
  unfold p3coV
  rw [← omegaHaarCompletion_reminimize_rebase]
  have h := r249_Q_ancestor o TreeN.zero arity4 (TreeN.zero_le _) [] Zc []
    (r249Amplitude TreeN.zero Zc) (r249_amp_balanced _ _)
  rw [r249_coeff_nil, r249_amp_selected, TreeR.ofQ_one, omegaHaarCompletion_scale_one] at h
  exact congrArg (J o g) h

theorem p3co_v_energy (o g : Node) : ip g (p3coV o g) (p3coV o g) = TreeR.ofQ (inv (natCast sixN) : QStar) := by
  rw [p3co_v_profile, r252_rebase_pair, r249_profile_self, p3front_quaternary_energy]

theorem p3co_v_normalized (o g : Node) : sixR * ip g (p3coV o g) (p3coV o g) = 𝟙 := by
  rw [p3co_v_energy, ← TreeR.ofQ_mul, mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))), TreeR.ofQ_one]

theorem p3co_detector_idem (o g : Node) (x : H g) :
    p3outDetector g (p3coBinary o) (p3coQuaternary o) (p3coV o g) sixR
      (p3outDetector g (p3coBinary o) (p3coQuaternary o) (p3coV o g) sixR x) =
    p3outDetector g (p3coBinary o) (p3coQuaternary o) (p3coV o g) sixR x :=
  p3out_detector_idem g _ _ _ x sixR (p3co_nested o) (p3co_v_dark o g) (p3co_v_fixed o g) (p3co_v_normalized o g)

theorem p3co_detector_energy (o g : Node) (x : H g) :
    ip g x (p3outDetector g (p3coBinary o) (p3coQuaternary o) (p3coV o g) sixR x) =
    omegaHaarCompletion_energy g (p3outDetector g (p3coBinary o) (p3coQuaternary o) (p3coV o g) sixR x) :=
  p3out_detector_energy g _ _ _ x sixR (p3co_nested o) (p3co_v_dark o g) (p3co_v_fixed o g) (p3co_v_normalized o g)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3co_nested
#print axioms LocalStar.Rootless.p3co_v_fixed
#print axioms LocalStar.Rootless.p3co_v_dark
#print axioms LocalStar.Rootless.p3co_v_profile
#print axioms LocalStar.Rootless.p3co_v_energy
#print axioms LocalStar.Rootless.p3co_v_normalized
#print axioms LocalStar.Rootless.p3co_detector_idem
#print axioms LocalStar.Rootless.p3co_detector_energy
