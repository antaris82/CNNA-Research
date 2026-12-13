import Phase3_0166.GenesisSpectralReadout
import Phase3_0167.GenesisFeedbackWedge

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ

private def q0 : PE := PE.var z
private def q1 : PE := PE.var (s z)
private def q2 : PE := PE.var (s (s z))
private def q3 : PE := PE.var (s (s (s z)))
private def q4 : PE := PE.var (s (s (s (s z))))
private def q5 : PE := PE.var (s (s (s (s (s z)))))

private theorem ffSelfSecantCert : polyCheck
    ((q0+q1*q2+q3) + -(q0+q4*q2+q5))
    ((q1 + -q4)*q2+(q3 + -q5)) = true := by decide +kernel

theorem ff_self_residual_secant (o : N) (K : H o → H o) (a b : R)
    (u v f r t : H o) (hK : ∀ i j, B o (K i) j = B o i (K j))
    (hu : f = A o (ffShiftedResponse o K a u) r)
    (hv : f = A o (ffShiftedResponse o K b v) t) :
    B o f u + -B o f v = (b + -a)*B o u v+(B o t u + -B o r v) := by
  have h1 : B o f u = B o (K v) u + b*B o v u + B o t u := by
    rw [hv,omegaHaarCompletion_pair_add_left]
    unfold ffShiftedResponse
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
  have h2 : B o f v = B o (K u) v + a*B o u v + B o r v := by
    rw [hu,omegaHaarCompletion_pair_add_left]
    unfold ffShiftedResponse
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
  rw [h1,h2,hK v u,omegaHaarCompletion_pair_comm o v (K u),omegaHaarCompletion_pair_comm o v u]
  exact polyCheck_sound (ρ := lookup [B o (K u) v,b,B o u v,B o t u,a,B o r v]) ffSelfSecantCert

theorem ff_self_exact_secant (o : N) (K : H o → H o) (a b : R)
    (u v f : H o) (hK : ∀ i j, B o (K i) j = B o i (K j))
    (hu : ffShiftedResponse o K a u = f) (hv : ffShiftedResponse o K b v = f) :
    B o f u + -B o f v = (b + -a)*B o u v := by
  have h1 : f = A o (ffShiftedResponse o K a u) (Z o) := by
    rw [hu,omegaHaarCompletion_add_zero]
  have h2 : f = A o (ffShiftedResponse o K b v) (Z o) := by
    rw [hv,omegaHaarCompletion_add_zero]
  have h := ff_self_residual_secant o K a b u v f (Z o) (Z o) hK h1 h2
  simp only [omegaHaarCompletion_pair_zero_left,neg_zero,add_zero] at h
  exact h

private theorem ffSelfRitzCert : polyCheck
    (q0 + -((q1+q1) + -q2))
    ((q0 + -q1) + -(q1 + -q2)) = true := by decide +kernel

theorem ff_self_ritz_energy_identity (o : N) (K : H o → H o) (u v f : H o)
    (hd : ∀ i j, K (D o i j) = D o (K i) (K j))
    (hK : ∀ i j, B o i (K j) = B o (K i) j) (hu : K u = f) :
    B o f u + -((B o f v+B o f v) + -B o v (K v)) =
      B o (D o u v) (K (D o u v)) := by
  rw [hd,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    hK u v,hu,omegaHaarCompletion_pair_comm o u f,omegaHaarCompletion_pair_comm o v f]
  exact polyCheck_sound (ρ := lookup [B o f u,B o f v,B o v (K v)]) ffSelfRitzCert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_self_residual_secant
#print axioms LocalStar.Rootless.ff_self_exact_secant
#print axioms LocalStar.Rootless.ff_self_ritz_energy_identity
