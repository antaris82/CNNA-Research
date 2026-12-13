import Phase3_0145.GlobalOutput
import Phase3_0146.ProvenanceMoments
import Phase3_0002.Approximation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "en" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "L" => p3csStep
local notation "J" => p3caBack
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "inp" => (fun z => p3daBinaryMode (oZ z) [])
local notation "r" => p3csEmitted
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "c" => TreeR.ofQ ((natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) : QStar) * inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))
local notation "half" => TreeR.ofQ (inv (natCast (TreeN.succ TreeN.one)) : QStar)

def p3orOutput (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  p3euOutput (OmegaNode.spine (z+TreeZ.oneZ)) (oZ z) x

theorem p3or_symm (z : TreeZ) (x y : H (oZ z)) :
    ip (oZ z) (p3orOutput z x) y = ip (oZ z) x (p3orOutput z y) := by
  unfold p3orOutput p3euOutput
  exact p3out_symm _ _ _ _ _ _

theorem p3or_idem (z : TreeZ) (x : H (oZ z)) :
    p3orOutput z (p3orOutput z x) = p3orOutput z x :=
  p3eu_concrete_output_idem _ _ _

theorem p3or_fixed_forward (z : TreeZ) (x : H (oZ z)) (hx : p3orOutput z x = x) :
    p3orOutput z (L z x) = L z x := p3ev_actual_output_invariant z x hx

theorem p3or_hold_orth (z : TreeZ) (x : H (oZ z)) (hx : p3orOutput z x = x) :
    ip (oZ z) (hld z) x = 𝟘 := by
  have h := (p3ev_output_char z x).mp hx
  dsimp only at h
  calc
    _ = ip (oZ z) (P (oZ z) (r249Deep (oZ z) TreeN.zero (TreeN.succ TreeN.one)
      [p3daBinaryChild,p3daBinaryChild]) (hld z)) x := by rw [omegaHaarCompletion_reminimize_selfAdjoint,h.1]
    _ = _ := h.2

theorem p3or_inlet_orth (z : TreeZ) (x : H (oZ z)) (hx : p3orOutput z x = x) :
    ip (oZ z) (inp z) x = 𝟘 := by
  have h := (p3ev_output_char z x).mp hx
  dsimp only at h
  calc
    _ = ip (oZ z) (P (oZ z) (r249Deep (oZ z) TreeN.zero (TreeN.succ TreeN.one)
      [p3daBinaryChild,p3daBinaryChild]) (inp z)) x := by rw [omegaHaarCompletion_reminimize_selfAdjoint,h.1]
    _ = _ := by
      rw [p3front_predecessor_shadow (oZ z) (TreeN.succ TreeN.one) (TreeN.zero_le _),
        omegaHaarCompletion_pair_scale_left,h.2,mul_zero]

theorem p3or_first_entry_dark (z : TreeZ) (x : H (oZ z)) (hx : p3orOutput z x = x) :
    ip (oZ z) (r z TreeN.zero) (L z x) = 𝟘 := by
  have he := p3cs_step_pair z (inp z) x
  dsimp only at he
  rw [p3ca_actual_i,r169Frame_pair_left,p3or_hold_orth z _ (p3or_fixed_forward z x hx),
    mul_zero,zero_add,p3or_inlet_orth z x hx] at he
  exact TreeR.eq_zero_of_mul_eq_zero_of_ne p3ca_c_ne he

theorem p3or_complement_forward (z : TreeZ) (x : H (oZ z)) (hx : p3orOutput z x = x)
    (hr : ∀ k : TreeN, ip (oZ z) (r z k) x = 𝟘) :
    p3orOutput z (L z x) = L z x ∧ ∀ k : TreeN, ip (oZ z) (r z k) (L z x) = 𝟘 := by
  refine ⟨p3or_fixed_forward z x hx,?_⟩
  intro k
  cases k with
  | nil => exact p3or_first_entry_dark z x hx
  | cons u k =>
    cases u
    change ip (oZ z) (r z (TreeN.succ k)) (L z x) = 𝟘
    rw [← p3cs_actual_shift,p3cs_step_pair,hr]

theorem p3or_back_step (z : TreeZ) (x : H (oZ z)) : J z (L z x) = x := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro y
  calc
    _ = ip (oZ z) (L z y) (L z (J z (L z x))) := (p3cs_step_pair z _ _).symm
    _ = ip (oZ z) (L z y) (L z x) := congrArg (ip (oZ z) (L z y)) (p3ca_step_back z _)
    _ = _ := p3cs_step_pair z _ _

theorem p3or_pullback_absorb (z : TreeZ) (x : H (oZ z)) :
    p3orOutput z (J z (p3orOutput z (L z x))) = p3orOutput z x := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro y
  calc
    _ = ip (oZ z) (p3orOutput z y) (J z (p3orOutput z (L z x))) := (p3or_symm z _ _).symm
    _ = ip (oZ z) (L z (p3orOutput z y)) (L z (J z (p3orOutput z (L z x)))) := (p3cs_step_pair z _ _).symm
    _ = ip (oZ z) (L z (p3orOutput z y)) (p3orOutput z (L z x)) := by rw [p3ca_step_back]
    _ = ip (oZ z) (p3orOutput z (L z (p3orOutput z y))) (L z x) := (p3or_symm z _ _).symm
    _ = ip (oZ z) (L z (p3orOutput z y)) (L z x) := by rw [p3or_fixed_forward z _ (p3or_idem z y)]
    _ = ip (oZ z) (p3orOutput z y) x := p3cs_step_pair z _ _
    _ = _ := p3or_symm z _ _

theorem p3or_output_monotone (z : TreeZ) (x : H (oZ z)) :
    en (oZ z) (p3orOutput z x) ≤ en (oZ z) (p3orOutput z (L z x)) := by
  calc
    _ = en (oZ z) (p3orOutput z (J z (p3orOutput z (L z x)))) :=
      congrArg (en (oZ z)) (p3or_pullback_absorb z x).symm
    _ ≤ en (oZ z) (J z (p3orOutput z (L z x))) :=
      p3b_projection_contraction (oZ z) (p3orOutput z) (p3or_symm z) (p3or_idem z) _
    _ = _ := by rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,p3ra_back_pair]

def p3orAverage (z : TreeZ) (x : H (oZ z)) : H (oZ z) := sc (oZ z) half (ad (oZ z) x (J z x))

def p3orScore (z : TreeZ) (x : H (oZ z)) : TreeR QStar := en (oZ z) (p3orOutput z (p3orAverage z x))

theorem p3or_average_commutes (z : TreeZ) (x : H (oZ z)) :
    p3orAverage z (L z x) = L z (p3orAverage z x) := by
  unfold p3orAverage
  rw [p3or_back_step,p3ca_step_scale,p3ca_step_add,p3ca_step_back]

theorem p3or_score_nonnegative (z : TreeZ) (x : H (oZ z)) : 𝟘 ≤ p3orScore z x :=
  omegaHaarCompletion_energy_nonneg _ _

theorem p3or_score_monotone (z : TreeZ) (x : H (oZ z)) : p3orScore z x ≤ p3orScore z (L z x) := by
  unfold p3orScore
  rw [p3or_average_commutes]
  exact p3or_output_monotone z _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3or_symm
#print axioms LocalStar.Rootless.p3or_idem
#print axioms LocalStar.Rootless.p3or_fixed_forward
#print axioms LocalStar.Rootless.p3or_hold_orth
#print axioms LocalStar.Rootless.p3or_inlet_orth
#print axioms LocalStar.Rootless.p3or_first_entry_dark
#print axioms LocalStar.Rootless.p3or_complement_forward
#print axioms LocalStar.Rootless.p3or_back_step
#print axioms LocalStar.Rootless.p3or_pullback_absorb
#print axioms LocalStar.Rootless.p3or_output_monotone
#print axioms LocalStar.Rootless.p3or_average_commutes
#print axioms LocalStar.Rootless.p3or_score_nonnegative
#print axioms LocalStar.Rootless.p3or_score_monotone
