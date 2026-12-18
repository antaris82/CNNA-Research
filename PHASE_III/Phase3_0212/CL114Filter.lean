import Phase3_0212.CL114Ritz
-- CL-114 (claim a18298a5bf18427caeb99a2e156738ee): accepted candidate file candidates/CL-114/a18298a5bf18427caeb99a2e156738ee/Filter.lean, body verbatim; integrated as native module Phase3_0212.CL114Filter; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "g" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "K" => ffMassTwoRates
local notation "two" => (𝟙+𝟙)
local notation "p0" => PE.var TreeN.zero
local notation "p1" => PE.var (TreeN.succ TreeN.zero)
local notation "p2" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "p3" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

theorem c114_rate_unit (a b : R) (h : a*a+b*b = 𝟙) :
    c114Rate a b = 𝟙+b*b := by
  unfold c114Rate
  rw [right_distrib,one_mul,right_distrib,←add_assoc,h]

theorem c114_rate_drop (a b c r : R) (hi : a*a+b*b = 𝟙)
    (hf : (c*a)*(c*a)+(c*r*b)*(c*r*b) = 𝟙) :
    c114Rate a b + -c114Rate (c*a) (c*r*b) =
      (c*c)*(a*a)*(b*b)*(𝟙 + -(r*r)) := by
  rw [c114_rate_unit _ _ hi,c114_rate_unit _ _ hf]
  have hc : polyCheck
    ((PE.one+p1*p1)+ -(PE.one+(p2*p3*p1)*(p2*p3*p1)))
    (((p2*p2)*(p0*p0)*(p1*p1)*(PE.one+ -(p3*p3))) +
      (p1*p1)*(PE.one+ -((p2*p0)*(p2*p0)+(p2*p3*p1)*(p2*p3*p1))) +
      ((p2*p3*p1)*(p2*p3*p1))*(p0*p0+p1*p1+ -PE.one)) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [a,b,c,r]) hc
  change _ = _ + (b*b)*(𝟙+ -((c*a)*(c*a)+(c*r*b)*(c*r*b))) +
    ((c*r*b)*(c*r*b))*(a*a+b*b+ -𝟙) at h
  rw [hi,hf,add_neg_cancel,mul_zero,mul_zero,add_zero,add_zero] at h
  exact h

theorem c114_rate_strict_drop (a b c r : R) (hi : a*a+b*b = 𝟙)
    (hf : (c*a)*(c*a)+(c*r*b)*(c*r*b) = 𝟙) (ha : 𝟘 < a*a)
    (hb : 𝟘 < b*b) (hc : 𝟘 < c*c) (hr : r*r < (𝟙 : R)) :
    c114Rate (c*a) (c*r*b) < c114Rate a b := by
  change RPos (c114Rate a b + -c114Rate (c*a) (c*r*b))
  rw [c114_rate_drop a b c r hi hf]
  exact (TreeR.pos_iff _).1 (TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos hc ha) hb)
    ((TreeR.pos_iff _).2 hr))

theorem c114_filter_differential (a b : R) (hu : a*a+b*b = 𝟙) :
    (c114Rate a b*a + -a, c114Rate a b*b + -(two*b)) = (a*b*b,-(a*a*b)) := by
  rw [c114_rate_unit a b hu]
  apply Prod.ext
  · have hc : polyCheck ((PE.one+p1*p1)*p0 + -p0) (p0*p1*p1) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b]) hc
  · have hc : polyCheck ((PE.one+p1*p1)*p1 + -((PE.one+PE.one)*p1))
        (-(p0*p0*p1) + (p0*p0+p1*p1+ -PE.one)*p1) = true := by decide +kernel
    have h := polyCheck_sound (ρ := lookup [a,b]) hc
    change _ = -(a*a*b) + (a*a+b*b+ -𝟙)*b at h
    exact h.trans (by rw [hu,add_neg_cancel,zero_mul,add_zero])

theorem c114_zero_axes (z : TreeZ) :
    c114Ritz z (c114Chart z 𝟙 𝟘) = Z (g z) ∧ c114Ritz z (c114Chart z 𝟘 𝟙) = Z (g z) := by
  have hn : c114Chart z 𝟘 𝟘 = Z (g z) := by
    unfold c114Chart
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  have h₀ : (𝟙*𝟙+𝟘*𝟘 : R) = 𝟙 := by rw [one_mul,zero_mul,add_zero]
  have h₁ : (𝟘*𝟘+𝟙*𝟙 : R) = 𝟙 := by rw [one_mul,zero_mul,zero_add]
  constructor
  · rw [c114_ritz_unit z _ _ h₀,mul_zero,mul_zero,neg_zero,hn]
  · rw [c114_ritz_unit z _ _ h₁,zero_mul,zero_mul,zero_mul,neg_zero,zero_mul,hn]

theorem c114_not_additive (z : TreeZ) :
    ¬ ∀ x y, c114Ritz z (A (g z) x y) = A (g z) (c114Ritz z x) (c114Ritz z y) := by
  intro h
  have hu : A (g z) (c114Chart z 𝟙 𝟘) (c114Chart z 𝟘 𝟙) = c114Chart z 𝟙 𝟙 := by
    unfold c114Chart
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
  have hh := h (c114Chart z 𝟙 𝟘) (c114Chart z 𝟘 𝟙)
  rw [hu,(c114_zero_axes z).1,(c114_zero_axes z).2,omegaHaarCompletion_add_zero,c114_ritz_chart] at hh
  have he := congrArg (B (g z) (c114High z)) hh
  rw [(c114_reads z _ _).2,omegaHaarCompletion_pair_zero_right,c114Rate] at he
  have : -(𝟙 : R) = 𝟘 := by
    have hk : polyCheck (((PE.one+PE.one)*PE.one) +
        -((PE.one*PE.one+(PE.one+PE.one)*PE.one*PE.one)*PE.one)) (-PE.one) = true := by decide +kernel
    have hd := (polyCheck_sound (ρ := lookup ([] : List R)) hk)
    exact hd.symm.trans he
  have hz := congrArg Neg.neg this
  rw [neg_neg,neg_zero] at hz
  exact TreeR.zero_ne_one hz.symm

theorem c114_transport_changes_rate (z : TreeZ) :
    let x := c114Low z
    let y := p3selTransport (-TreeZ.oneZ) (g z) x
    B (g z) x x = 𝟙 ∧ B (g z) y y = 𝟙 ∧
      B (g z) (K z x) x = 𝟙 ∧ B (g z) (K z y) y = two := by
  dsimp only
  have hstep : p3selTransport (-TreeZ.oneZ) (g z) (c114Low z) = c114High z :=
    ff_mass_canonical_mode_step z
  have h₀ : c114Chart z 𝟙 𝟘 = c114Low z := by
    unfold c114Chart
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  have h₁ : c114Chart z 𝟘 𝟙 = c114High z := by
    unfold c114Chart
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
  rw [hstep,← h₀,← h₁,c114_pair,c114_pair,c114_rate_read,c114_rate_read]
  simp only [c114Rate,mul_one,mul_zero,add_zero,zero_add,and_self]

theorem c114_filter_high_bound (a b c r : R)
    (hf : (c*a)*(c*a)+(c*r*b)*(c*r*b) = 𝟙)
    (hu : 𝟘 ≤ (c*r*b)*(c*r*b)) (hr : 𝟘 ≤ (r*r)*(b*b)) :
    (a*a)*((c*r*b)*(c*r*b)) ≤ (r*r)*(b*b) := by
  have hc : polyCheck ((p0*p0)*((p2*p3*p1)*(p2*p3*p1)))
      (((p3*p3)*(p1*p1))*((p2*p0)*(p2*p0))) = true := by decide +kernel
  have he := polyCheck_sound (ρ := lookup [a,b,c,r]) hc
  change (a*a)*((c*r*b)*(c*r*b)) = (r*r)*(b*b)*((c*a)*(c*a)) at he
  rw [he]
  have hl := TreeR.add_le_add_left ((c*a)*(c*a)) hu
  rw [add_zero,hf] at hl
  have hh := TreeR.mul_le_mul_of_nonneg_left hr hl
  rwa [mul_one] at hh

theorem c114_not_stationary_mixture (z : TreeZ) (a b : R) (hu : a*a+b*b = 𝟙)
    (ha : (𝟘 : R) < a*a) (hb : (𝟘 : R) < b*b) :
    c114Ritz z (c114Chart z a b) ≠ Z (g z) := by
  intro h
  have he := (c114_unit_tangent_norm z a b hu).2
  rw [h,omegaHaarCompletion_pair_zero_right] at he
  have hp := TreeR.mul_pos ha hb
  rw [← he] at hp
  exact TreeR.lt_irrefl _ hp

theorem c114_unscaled_loss (a b r : R) (hu : a*a+b*b = 𝟙) :
    𝟙 + -(a*a+(r*b)*(r*b)) = (b*b)*(𝟙+ -(r*r)) := by
  have hc : polyCheck ((p0*p0+p1*p1)+ -(p0*p0+(p2*p1)*(p2*p1)))
      ((p1*p1)*(PE.one+ -(p2*p2))) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [a,b,r]) hc
  change (a*a+b*b)+ -(a*a+(r*b)*(r*b)) = _ at h
  rwa [hu] at h

theorem c114_high_weight_derivative (a b : R) (hu : a*a+b*b = 𝟙) :
    two*b*(c114Rate a b*b + -(two*b)) = -(two*(a*a)*(b*b)) := by
  have hd := congrArg Prod.snd (c114_filter_differential a b hu)
  change c114Rate a b*b + -(two*b) = -(a*a*b) at hd
  rw [hd]
  have hc : polyCheck ((PE.one+PE.one)*p1*(-(p0*p0*p1)))
      (-((PE.one+PE.one)*(p0*p0)*(p1*p1))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b]) hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c114_rate_unit
#print axioms LocalStar.Rootless.c114_rate_drop
#print axioms LocalStar.Rootless.c114_rate_strict_drop
#print axioms LocalStar.Rootless.c114_filter_differential
#print axioms LocalStar.Rootless.c114_zero_axes
#print axioms LocalStar.Rootless.c114_not_additive
#print axioms LocalStar.Rootless.c114_transport_changes_rate
#print axioms LocalStar.Rootless.c114_filter_high_bound
#print axioms LocalStar.Rootless.c114_not_stationary_mixture
#print axioms LocalStar.Rootless.c114_unscaled_loss
#print axioms LocalStar.Rootless.c114_high_weight_derivative
