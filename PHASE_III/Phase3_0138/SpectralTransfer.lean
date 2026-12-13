import Phase3_0104.RecordReturn
import Phase3_0104.BinaryAtoms
import Phase3_0133.DirectedCapture

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "B" => omegaHaarCompletion_pair o
local notation "E" => omegaHaarCompletion_energy o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "X" => p3daBinaryMode o []
local notation "Y" => p3daBinaryMode o [p3daBinaryChild]
local notation "W" => p3dbFive o (r249Base o TreeN.zero)
  (r249Deep o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild])
local notation "f" => ((natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) : QStar) * inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))

theorem p3eq_spectral_forward :
    cnnaBinaryShell o [p3daBinaryChild] (W X) = omegaHaarCompletion_scale o (TreeR.ofQ f) Y := by
  have h := cnnaMixedBinarySixThreeReadout o
  dsimp only at h
  have he := cnnaMixedBinarySixFiveNoPadding o X (p3da_binary_mode_fixed o [])
  dsimp only at he
  change W X = _ at he
  rw [cnna_binary_shell_rank_one, omegaHaarCompletion_pair_comm o (W X) Y, he, h]

theorem p3eq_spectral_reverse :
    cnnaBinaryShell o [] (W Y) = omegaHaarCompletion_scale o (TreeR.ofQ f) X := by
  have h := cnnaMixedBinarySixThreeReadout o
  dsimp only at h
  have he := cnnaMixedBinarySixFiveNoPadding o X (p3da_binary_mode_fixed o [])
  dsimp only at he
  change W X = _ at he
  have hp := p3db_five_pair o (r249Base o TreeN.zero)
    (r249Deep o TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild]) X (W Y)
  rw [p3db_five_involution] at hp
  rw [cnna_binary_shell_rank_one, omegaHaarCompletion_pair_comm o (W Y) X,
    ← hp, omegaHaarCompletion_pair_comm o (W X) Y, he, h]

theorem p3eq_spectral_forward_energy :
    E (cnnaBinaryShell o [p3daBinaryChild] (W X)) = TreeR.ofQ (f*f) := by
  rw [p3eq_spectral_forward, omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self, p3da_binary_mode_unit, mul_one, ← TreeR.ofQ_mul]

theorem p3eq_spectral_reverse_energy :
    E (cnnaBinaryShell o [] (W Y)) = TreeR.ofQ (f*f) := by
  rw [p3eq_spectral_reverse, omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self, p3da_binary_mode_unit, mul_one, ← TreeR.ofQ_mul]

end

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "E" => omegaHaarCompletion_energy g
local notation "Z" => omegaHaarCompletion_zero g
local notation "U" => p3selTransport (-TreeZ.oneZ) g

theorem p3eq_mixed_capture (z : TreeZ) (b : TreeN) :
    let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
    let x := p3daBinaryMode t []
    let y := p3dbFive t (r249Base t TreeN.zero)
      (r249Deep t TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild]) x
    let v := omegaHaarCompletion_rebase t g y
    P ⟨.spine (z+TreeZ.oneZ),b⟩ v = Z ∧
      ∀ n : TreeN, E (P ⟨.spine (z+TreeZ.oneZ),b⟩ (p3dotCaptureOrbit g U v (TreeN.succ n))) = 𝟙 := by
  intro t x y v
  have hy : omegaHaarCompletion_reminimize t (r249Base t TreeN.zero) y = y :=
    p3db_five_binary_return t x (p3da_binary_mode_fixed t [])
  have hv : P ⟨t,TreeN.zero⟩ v = v := by
    change P ⟨t,TreeN.zero⟩ (omegaHaarCompletion_rebase t g y) = _
    rw [← omegaHaarCompletion_reminimize_rebase]
    exact congrArg (omegaHaarCompletion_rebase t g) hy
  have hu : E v = 𝟙 := by
    change E (omegaHaarCompletion_rebase t g y) = _
    rw [omegaHaarCompletion_energy_rebase, ← omegaHaarCompletion_pair_self]
    change omegaHaarCompletion_pair t _ _ = _
    change omegaHaarCompletion_pair t (p3dbFive t _ _ x) (p3dbFive t _ _ x) = _
    rw [p3db_five_pair]
    exact p3da_binary_mode_unit t []
  have hl : TreeN.PathLT TreeN.one (r248Arity b) :=
    TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.zero_lt_succ b)
  have hf : P ⟨.spine z,b⟩ v = v :=
    p3ek_threshold_fixed g z z b TreeN.one (TreeN.succ_ne_zero _) (TreeZ.le_refl z) hl v hv
  refine ⟨?_,fun n => (p3ek_spine_capture_energy g z b v hf n).trans hu⟩
  apply p3ek_threshold_zero g (z+TreeZ.oneZ) z b TreeN.one (TreeN.succ_ne_zero _) _ v hv
  intro h
  have hn : TreeZ.NonNeg (z + -(z+TreeZ.oneZ)) := h.1
  rw [CRing.neg_add, ← CSR.add_assoc, CRing.add_neg_cancel, CSR.zero_add] at hn
  exact TreeZ.not_nonNeg_neg_ofN_succ TreeN.zero hn

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eq_spectral_forward
#print axioms LocalStar.Rootless.p3eq_spectral_reverse
#print axioms LocalStar.Rootless.p3eq_spectral_forward_energy
#print axioms LocalStar.Rootless.p3eq_spectral_reverse_energy
#print axioms LocalStar.Rootless.p3eq_mixed_capture
