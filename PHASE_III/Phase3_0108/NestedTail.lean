import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import Phase3_0104.BinaryAtoms
import RESEARCH_R244_BINARY_Q.R244C_FamilyNull

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem cnna107_trunc_energy_deficit (b d : TreeN) (h : TreeN.PathLE b d) (i : TreeN) :
    r248CEnergy b d +
      -omegaHaarFiniteEnergyPair (r248Trunc b d h i) (r248Trunc b d h i) =
      r248CEnergy b d * omegaNoteDecay (TreeN.succ b) i := by
  rw [r248C_trunc_energy, left_distrib, mul_one, mul_neg, neg_add, neg_neg, ← add_assoc,
    add_neg_cancel, zero_add]

theorem cnna107_trunc_energy_increment (b d : TreeN) (h : TreeN.PathLE b d) (i m : TreeN) :
    omegaHaarFiniteEnergyPair (r248Trunc b d h (m+i)) (r248Trunc b d h (m+i)) +
      -omegaHaarFiniteEnergyPair (r248Trunc b d h i) (r248Trunc b d h i) =
      r248CEnergy b d * (omegaNoteDecay (TreeN.succ b) i +
        -omegaNoteDecay (TreeN.succ b) (m+i)) := by
  rw [r248C_trunc_energy, r248C_trunc_energy, ← mul_neg, ← left_distrib, add_sub_add_left,
    neg_neg, add_comm]

local notation "b" => TreeN.zero
local notation "d" => TreeN.succ TreeN.zero
local notation "two" => TreeN.succ (TreeN.succ TreeN.zero)
local notation "h" => TreeN.zero_le d
local notation "q" => (𝟙 + 𝟙 : QStar)
local notation "c" => p3daBinaryChild

theorem cnna107_binary_ternary_energy :
    r248CEnergy b d = eps (K := QStar) (TreeN.succ two) := (r248C_energy_binary b).trans r244C_lambda_q3

theorem cnna107_binary_eta_two_norm :
    r249NormSq b two = (inv q*inv q) + 𝟙 := by
  change (inv q*inv q)*((inv q*inv q)*𝟘+𝟙)+𝟙 = _
  rw [mul_zero, zero_add, mul_one]

theorem cnna107_binary_pair_project_two (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reminimize o (r249Base o b) (r249Profile o b d h [c,c]) =
      omegaHaarCompletion_scale o (TreeR.ofQ (eps (K := QStar) (TreeN.succ two))) (r249Eta o b [c,c]) := by
  rw [← cnna107_binary_ternary_energy]
  exact r249_profile_projection o b d h [c] c []

theorem cnna107_binary_trunc_energy (N : TreeN) :
    omegaHaarFiniteEnergyPair (r248Trunc b d h N) (r248Trunc b d h N) =
      eps (K := QStar) (TreeN.succ two) * (𝟙 + -omegaNoteDecay d N) := by
  rw [r248C_trunc_energy, cnna107_binary_ternary_energy]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.cnna107_trunc_energy_deficit
#print axioms LocalStar.Rootless.cnna107_trunc_energy_increment
#print axioms LocalStar.Rootless.cnna107_binary_ternary_energy
#print axioms LocalStar.Rootless.cnna107_binary_eta_two_norm
#print axioms LocalStar.Rootless.cnna107_binary_pair_project_two
#print axioms LocalStar.Rootless.cnna107_binary_trunc_energy
