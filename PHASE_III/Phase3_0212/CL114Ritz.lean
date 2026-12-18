import Phase3_0163.GenesisMassTransport
import Phase3_0163.GenesisMassBoostCriterion
import Phase3_0167.GenesisRegionalFeedback
-- CL-114 (claim a18298a5bf18427caeb99a2e156738ee): accepted candidate file candidates/CL-114/a18298a5bf18427caeb99a2e156738ee/Ritz.lean, body verbatim; integrated as native module Phase3_0212.CL114Ritz.

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "g" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "K" => ffMassTwoRates
local notation "F" => TreeR.ofQ
local notation "two" => (𝟙+𝟙)
local notation "p0" => PE.var TreeN.zero
local notation "p1" => PE.var (TreeN.succ TreeN.zero)
local notation "p2" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "p3" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

def c114Low (z : TreeZ) : H (g z) := p3daBinaryMode (g z) []
def c114High (z : TreeZ) : H (g z) := p3daBinaryMode (g z) [p3daBinaryChild]

def c114Chart (z : TreeZ) (a b : R) : H (g z) :=
  A (g z) (S (g z) a (c114Low z)) (S (g z) b (c114High z))

def c114Ritz (z : TreeZ) : H (g z) → H (g z) := ffFeedbackRitz (g z) (K z)

theorem c114_native_chart (z : TreeZ) (a b : QStar) :
    c114Chart z (F a) (F b) = ffMassTwoChart z a b := rfl

theorem c114_pair (z : TreeZ) (a b c d : R) :
    B (g z) (c114Chart z a b) (c114Chart z c d) = a*c+b*d := by
  have hn : ([] : R248Word TreeN.zero) ≠ [p3daBinaryChild] := by decide
  unfold c114Chart c114Low c114High
  simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    p3da_binary_mode_unit, p3da_binary_mode_orth _ _ _ hn,
    p3da_binary_mode_orth _ _ _ (Ne.symm hn),mul_zero,mul_one,add_zero,zero_add]
  rw [mul_comm c a,mul_comm d b]

theorem c114_reads (z : TreeZ) (a b : R) :
    B (g z) (c114Low z) (c114Chart z a b) = a ∧
    B (g z) (c114High z) (c114Chart z a b) = b := by
  have hn : ([] : R248Word TreeN.zero) ≠ [p3daBinaryChild] := by decide
  unfold c114Chart c114Low c114High
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    p3da_binary_mode_unit,p3da_binary_mode_orth _ _ _ hn,
    p3da_binary_mode_orth _ _ _ (Ne.symm hn),mul_zero,mul_one,add_zero,zero_add,and_self]

theorem c114_rates (z : TreeZ) (a b : R) :
    K z (c114Chart z a b) = c114Chart z a (two*b) := by
  unfold ffMassTwoRates
  have h := c114_reads z a b
  change A (g z) (S (g z) (B (g z) (c114Low z) _) (c114Low z))
    (S (g z) (omegaRealTwo * B (g z) (c114High z) _) (c114High z)) = _
  rw [h.1,h.2,omegaRealTwo]
  rfl

def c114Rate (a b : R) : R := a*a+two*b*b

theorem c114_rate_read (z : TreeZ) (a b : R) :
    B (g z) (K z (c114Chart z a b)) (c114Chart z a b) = c114Rate a b := by
  rw [c114_rates,c114_pair,c114Rate]

theorem c114_ritz_chart (z : TreeZ) (a b : R) :
    c114Ritz z (c114Chart z a b) =
      c114Chart z (a + -(c114Rate a b*a)) (two*b + -(c114Rate a b*b)) := by
  unfold c114Ritz ffFeedbackRitz
  rw [c114_rate_read,c114_rates]
  apply omegaHaarCompletion_pair_ext (g z)
  intro w
  unfold c114Chart
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right]
  have hc : polyCheck
    ((p0*p2+((PE.one+PE.one)*p1)*p3) +
      -((p0*p0+(PE.one+PE.one)*p1*p1)*(p0*p2+p1*p3)))
    ((p0 + -((p0*p0+(PE.one+PE.one)*p1*p1)*p0))*p2 +
      ((PE.one+PE.one)*p1 + -((p0*p0+(PE.one+PE.one)*p1*p1)*p1))*p3) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,B (g z) w (c114Low z),B (g z) w (c114High z)]) hc

theorem c114_ritz_unit (z : TreeZ) (a b : R) (hu : a*a+b*b = 𝟙) :
    c114Ritz z (c114Chart z a b) = c114Chart z (-(a*b*b)) (a*a*b) := by
  rw [c114_ritz_chart]
  have hc : polyCheck (p0 + -((p0*p0+(PE.one+PE.one)*p1*p1)*p0))
      (-(p0*p1*p1)+(PE.one+ -(p0*p0+p1*p1))*p0) = true := by decide +kernel
  have hd : polyCheck ((PE.one+PE.one)*p1 + -((p0*p0+(PE.one+PE.one)*p1*p1)*p1))
      (p0*p0*p1+(PE.one+PE.one)*(PE.one+ -(p0*p0+p1*p1))*p1) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [a,b]) hc
  have k := polyCheck_sound (ρ := lookup [a,b]) hd
  change a + -(c114Rate a b*a) = -(a*b*b)+(𝟙+ -(a*a+b*b))*a at h
  change two*b + -(c114Rate a b*b) = a*a*b+two*(𝟙+ -(a*a+b*b))*b at k
  rw [hu,add_neg_cancel,zero_mul,add_zero] at h
  rw [hu,add_neg_cancel,mul_zero,zero_mul,add_zero] at k
  rw [h,k]

theorem c114_unit_tangent_norm (z : TreeZ) (a b : R) (hu : a*a+b*b = 𝟙) :
    let x := c114Chart z a b
    let r := c114Ritz z x
    B (g z) x r = 𝟘 ∧ B (g z) r r = (a*a)*(b*b) := by
  dsimp only
  rw [c114_ritz_unit z a b hu,c114_pair,c114_pair]
  constructor
  · have hc : polyCheck (p0*(-(p0*p1*p1))+p1*(p0*p0*p1)) PE.zero = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b]) hc
  · have hc : polyCheck ((-(p0*p1*p1))*(-(p0*p1*p1))+(p0*p0*p1)*(p0*p0*p1))
        ((p0*p0)*(p1*p1)*(p0*p0+p1*p1)) = true := by decide +kernel
    have h := polyCheck_sound (ρ := lookup [a,b]) hc
    change _ = (a*a)*(b*b)*(a*a+b*b) at h
    exact h.trans (by rw [hu,mul_one])

theorem c114_wave_ritz_binding (z : TreeZ) (v : R186DiracCore TreeN.two) :
    let x := ffMassWaveChart z v.2
    let y := ffMassWaveChart z ((cnnaWaveGenerator TreeN.two
      (cnnaWaveGenerator TreeN.two v)).2.neg)
    c114Ritz z x = D (g z) y (S (g z) (B (g z) y x) x) := by
  dsimp only
  rw [ff_mass_wave_square_on_named_carrier]
  rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c114Low
#print axioms LocalStar.Rootless.c114High
#print axioms LocalStar.Rootless.c114Chart
#print axioms LocalStar.Rootless.c114Ritz
#print axioms LocalStar.Rootless.c114_native_chart
#print axioms LocalStar.Rootless.c114_pair
#print axioms LocalStar.Rootless.c114_reads
#print axioms LocalStar.Rootless.c114_rates
#print axioms LocalStar.Rootless.c114Rate
#print axioms LocalStar.Rootless.c114_rate_read
#print axioms LocalStar.Rootless.c114_ritz_chart
#print axioms LocalStar.Rootless.c114_ritz_unit
#print axioms LocalStar.Rootless.c114_unit_tangent_norm
#print axioms LocalStar.Rootless.c114_wave_ritz_binding
