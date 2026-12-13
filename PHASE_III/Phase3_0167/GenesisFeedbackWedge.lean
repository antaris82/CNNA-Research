import Phase3_0165.GenesisFlagArityTail

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => ffArityWedge
local notation "R" => TreeR QStar
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero

private def w0 : PE := PE.var z
private def w1 : PE := PE.var (s z)
private def w2 : PE := PE.var (s (s z))
private def w3 : PE := PE.var (s (s (s z)))
private def w4 : PE := PE.var (s (s (s (s z))))
private def w5 : PE := PE.var (s (s (s (s (s z)))))
private def w6 : PE := PE.var (s (s (s (s (s (s z))))))

private theorem ffFeedbackWedgePairCert : polyCheck
    (w0*(w1*w4 + -(w3*w5)) + -(w2*(w1*w5 + -(w3*w6))))
    ((w0*w1)*w4 + (w2*w3)*w6 + -((w0*w3+w2*w1)*w5)) = true := by decide +kernel

theorem ff_feedback_wedge_pair (o : N) (f r x y : H o) :
    B o (W o f r x) (W o f r y) =
      (B o r x * B o r y)*B o f f + (B o x f * B o y f)*B o r r +
        -((B o r x * B o y f + B o x f * B o r y)*B o f r) := by
  unfold ffArityWedge
  rw [omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm o r f]
  exact polyCheck_sound (ρ := lookup [B o r x,B o r y,B o x f,B o y f,B o f f,B o f r,B o r r])
    ffFeedbackWedgePairCert

private theorem ffFeedbackWedgeSplitCert : polyCheck
    ((w0*w0)*PE.one+(w1*w1)*w2 + -((w0*w1+w1*w0)*w2))
    (((w2 + -(w2*w2))*(w1*w1)) + (w0 + -(w2*w1))*(w0 + -(w2*w1))) = true := by decide +kernel

theorem ff_feedback_wedge_energy_split (o : N) (f r x : H o)
    (hu : B o f f = 𝟙) (hr : B o f r = B o r r) :
    B o (W o f r x) (W o f r x) =
      (B o r r + -(B o r r*B o r r))*(B o x f*B o x f) +
        (B o r x + -(B o r r*B o x f))*(B o r x + -(B o r r*B o x f)) := by
  rw [ff_feedback_wedge_pair,hu,hr]
  exact polyCheck_sound (ρ := lookup [B o r x,B o x f,B o r r]) ffFeedbackWedgeSplitCert

theorem ff_feedback_wedge_lower (o : N) (f r x : H o)
    (hu : B o f f = 𝟙) (hr : B o f r = B o r r) :
    (B o r r + -(B o r r*B o r r))*(B o x f*B o x f) ≤
      B o (W o f r x) (W o f r x) := by
  rw [ff_feedback_wedge_energy_split o f r x hu hr]
  have h := TreeR.add_le_add_left ((B o r r + -(B o r r*B o r r))*(B o x f*B o x f))
    (omegaReal_square_nonneg (B o r x + -(B o r r*B o x f)))
  rw [add_zero] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_feedback_wedge_pair
#print axioms LocalStar.Rootless.ff_feedback_wedge_energy_split
#print axioms LocalStar.Rootless.ff_feedback_wedge_lower
