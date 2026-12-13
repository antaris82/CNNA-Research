import Phase3_0139.DiagonalReadout
import Phase3_0138.SpectralTransfer
import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "B" => omegaHaarCompletion_pair o
local notation "D" => omegaHaarCompletion_difference o
local notation "X" => p3daBinaryMode o []
local notation "Y" => p3daBinaryMode o [p3daBinaryChild]
local notation "W" => p3dbFive o (r249Base o TreeN.zero)
  (r249Deep o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild])
local notation "a" => (-((natCast (TreeN.succ (TreeN.succ TreeN.one)) : QStar) * inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))
local notation "b" => ((natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) : QStar) * inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))

theorem p3er_frame_saturation (e f z : H) (h : r170OrthonormalFrame o e f)
    (r s : TreeR QStar) (hz : B z z = 𝟙) (hr : B z e = r) (hs : B z f = s)
    (hn : r*r+s*s=𝟙) : z = r169Frame o e f r s := by
  let v := r169Frame o e f r s
  have hv : B v v = 𝟙 := by
    change B (r169Frame o e f r s) (r169Frame o e f r s) = 𝟙
    rw [r169Frame_pair o e f 𝟙 𝟙 h.1 h.2.1 h.2.2,one_mul,one_mul,hn]
  have hzv : B z v = 𝟙 := by
    change B z (r169Frame o e f r s) = 𝟙
    rw [r169Frame_pair_right,hr,hs,hn]
  have hvz : B v z = 𝟙 := (omegaHaarCompletion_pair_comm o v z).trans hzv
  apply (omegaHaarCompletion_difference_zero_iff o z v).mp
  apply (omegaHaarCompletion_pair_definite o _).mp
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right]
  simp only [hz,hzv,hvz,hv,add_neg_cancel,neg_zero,add_zero]

theorem p3er_witness_forward : W X = r169Frame o X Y (TreeR.ofQ a) (TreeR.ofQ b) := by
  have he := cnnaMixedBinarySixFiveNoPadding o X (p3da_binary_mode_fixed o [])
  dsimp only at he
  change W X = _ at he
  have hx := p3eqHost_diag_readout o
  have hy := cnnaMixedBinarySixThreeReadout o
  dsimp only at hx hy
  have ho : r170OrthonormalFrame o X Y :=
    ⟨p3da_binary_mode_unit o [],p3da_binary_mode_unit o [p3daBinaryChild],
      p3da_binary_mode_orth o [p3daBinaryChild] [] (by intro h; cases h)⟩
  apply p3er_frame_saturation o X Y (W X) ho
  · rw [p3db_five_pair,p3da_binary_mode_unit]
  · rw [omegaHaarCompletion_pair_comm o (W X) X,he]
    exact hx
  · rw [omegaHaarCompletion_pair_comm o (W X) Y,he]
    exact hy
  · rw [← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add,← TreeR.ofQ_one]
    apply congrArg TreeR.ofQ
    rw [neg_mul_neg, mul_mul_mul_comm, mul_mul_mul_comm (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))), ← right_distrib, show (natCast (TreeN.succ (TreeN.succ TreeN.one)) * natCast (TreeN.succ (TreeN.succ TreeN.one)) + natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) * natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) : QStar) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) * natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) from TOField.le_antisymm (by decide +kernel) (by decide +kernel), mul_mul_mul_comm, mul_inv_cancel' (Ne.symm (TOField.ne_of_lt (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))), mul_one]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3er_frame_saturation
#print axioms LocalStar.Rootless.p3er_witness_forward
