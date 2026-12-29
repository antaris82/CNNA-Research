import D2Scale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget CNNA.SeriesD2Scale

namespace CNNA.SeriesD2Normal

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "N" => OmegaNode TreeN.zero
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "L" => scaleArity
local notation "T" => EarlyInlet.scaledTime
local notation "v0" => PE.var TreeN.zero
local notation "v1" => PE.var (TreeN.succ TreeN.zero)
local notation "v2" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "e1" => PE.one
local notation "e2" => (PE.one + PE.one)
local notation "e4" => ((PE.one + PE.one)*(PE.one + PE.one))
local notation "e8" => ((PE.one + PE.one)*((PE.one + PE.one)*(PE.one + PE.one)))

private theorem nn1 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one

private theorem of_diff {x y d : F} (hd : 𝟘 ≤ d) (h : x + d = y) : x ≤ y := by
    have g := TreeR.add_le_add_left x hd
    rw [add_zero,h] at g
    exact g

private theorem diff {x y : F} (h : x ≤ y) : 𝟘 ≤ y + -x := c109_sub_nonneg_of_le h

private theorem prod_le {x x' y y' : F} (hx : 𝟘 ≤ x) (h : x ≤ x') (hy : 𝟘 ≤ y') (g : y ≤ y') :
        x*y ≤ x'*y' := by
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hx g
    have h₂ := TreeR.mul_le_mul_of_nonneg_left hy h
    rw [mul_comm y',mul_comm y'] at h₂
    exact TreeR.le_trans h₁ h₂

/-- Bounds for the coefficients at every admitted width. -/
theorem coefficient_bounds (b : TreeN) :
        𝟙 ≤ rate b ∧ rate b ≤ oct ∧ 𝟙 ≤ oct * a b ∧ a b ≤ 𝟙 := by
    let t : F := ofQ (c109T b)
    let l : F := ofQ (ffGapAdjacent b)
    have ht : 𝟘 ≤ t := by
        change (𝟘 : F) ≤ ofQ _
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b))
    have hs : 𝟘 ≤ 𝟙 + -(t+t) := by
        have h := ofQ_le_ofQ (c109_one_sub_two_t b)
        rw [ofQ_zero,ofQ_add,ofQ_neg,ofQ_add,ofQ_one] at h
        exact h
    have hu : 𝟘 ≤ 𝟙 + -t := by
        have h := c109_add_nonneg hs ht
        have e : (𝟙 + -(t+t)) + t = 𝟙 + -t := polyCheck_sound (ρ := lookup [t])
            (show polyCheck ((e1 + -(v0+v0))+v0) (e1 + -v0) = true from by decide +kernel)
        rw [e] at h
        exact h
    have hl : l = t*t*(𝟙 + -t) := by
        change ofQ (ffGapAdjacent b) = _
        rw [c109_lam_t,ofQ_mul,ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
    have hl0 : 𝟘 ≤ l := by
        rw [hl]
        exact c109_mul_nonneg (c109_mul_nonneg ht ht) hu
    -- 1 - 8 l = (1-2t) + 2t (1-2t)^2
    have hm : 𝟘 ≤ 𝟙 + -(oct*l) := by
        have h := c109_add_nonneg hs (c109_mul_nonneg (c109_add_nonneg ht ht)
            (c109_mul_nonneg hs hs))
        have e : (𝟙 + -(t+t)) + (t+t)*((𝟙 + -(t+t))*(𝟙 + -(t+t))) = 𝟙 + -(oct*(t*t*(𝟙 + -t))) :=
            polyCheck_sound (ρ := lookup [t]) (show polyCheck
                ((e1 + -(v0+v0)) + (v0+v0)*((e1 + -(v0+v0))*(e1 + -(v0+v0))))
                (e1 + -(e8*(v0*v0*(e1 + -v0)))) = true from by decide +kernel)
        rw [e,← hl] at h
        exact h
    have hl1 : 𝟘 ≤ 𝟙 + -l := by
        have h := c109_add_nonneg hm (c109_mul_nonneg
            (show 𝟘 ≤ oct + -𝟙 from by
                have g := c109_add_nonneg nn1 (c109_add_nonneg (c109_add_nonneg nn1 nn1)
                    (c109_add_nonneg (c109_add_nonneg nn1 nn1) (c109_add_nonneg nn1 nn1)))
                have e : (𝟙 : F) + ((𝟙+𝟙)+((𝟙+𝟙)+(𝟙+𝟙))) = oct + -𝟙 :=
                    polyCheck_sound (ρ := lookup []) (show polyCheck
                        (e1 + (e2+(e2+e2))) (e8 + -e1) = true from by decide +kernel)
                rw [e] at g
                exact g) hl0)
        have e : (𝟙 + -(oct*l)) + (oct + -𝟙)*l = 𝟙 + -l :=
            polyCheck_sound (ρ := lookup [oct,l]) (show polyCheck
                ((e1 + -(v0*v1)) + (v0 + -e1)*v1) (e1 + -v1) = true from by decide +kernel)
        rw [e] at h
        exact h
    have hoct : (𝟘 : F) ≤ oct := c109_mul_nonneg (c109_add_nonneg nn1 nn1)
        (c109_mul_nonneg (c109_add_nonneg nn1 nn1) (c109_add_nonneg nn1 nn1))
    have hr : rate b = oct*((𝟙 + -t)*(𝟙 + -l)) := rate_formula b
    have ha : a b = 𝟙 + -(oct*(l*(𝟙 + -l))) := cl104_a_closed b
    refine ⟨?_,?_,?_,?_⟩
    · -- rate - 1 = (1-2t)(1-l)4 + 4(1-l) - 1, and 4(1-l) - 1 = (1-8l) + 2 + 4l
      have h₁ := c109_mul_nonneg (c109_mul_nonneg (c109_add_nonneg nn1 nn1)
          (c109_add_nonneg nn1 nn1)) (c109_mul_nonneg hs hl1)
      have h₂ := c109_add_nonneg hm (c109_add_nonneg (c109_add_nonneg nn1 nn1)
          (c109_mul_nonneg (c109_mul_nonneg (c109_add_nonneg nn1 nn1) (c109_add_nonneg nn1 nn1)) hl0))
      apply of_diff (c109_add_nonneg h₁ h₂)
      rw [hr]
      exact polyCheck_sound (ρ := lookup [t,l]) (show polyCheck
          (e1 + (e4*((e1 + -(v0+v0))*(e1 + -v1)) + ((e1 + -(e8*v1)) + (e2 + e4*v1))))
          (e8*((e1 + -v0)*(e1 + -v1))) = true from by decide +kernel)
    · have h := c109_mul_nonneg hoct (c109_add_nonneg ht (c109_mul_nonneg hu hl0))
      apply of_diff h
      rw [hr]
      exact polyCheck_sound (ρ := lookup [t,l]) (show polyCheck
          (e8*((e1 + -v0)*(e1 + -v1)) + e8*(v0 + (e1 + -v0)*v1)) e8 = true from by decide +kernel)
    · have h₁ := c109_mul_nonneg hm hm
      have h₂ := c109_mul_nonneg (c109_add_nonneg (c109_add_nonneg nn1 nn1)
          (c109_mul_nonneg (c109_add_nonneg nn1 nn1) (c109_add_nonneg nn1 nn1))) hm
      apply of_diff (c109_add_nonneg h₁ h₂)
      rw [ha]
      exact polyCheck_sound (ρ := lookup [l]) (show polyCheck
          (e1 + ((e1 + -(e8*v0))*(e1 + -(e8*v0)) + (e2 + e4)*(e1 + -(e8*v0))))
          (e8*(e1 + -(e8*(v0*(e1 + -v0))))) = true from by decide +kernel)
    · apply of_diff (c109_mul_nonneg hoct (c109_mul_nonneg hl0 hl1))
      rw [ha,add_assoc,add_comm (-_),add_neg_cancel,add_zero]

/-- The rescaled emitted fraction. -/
def emitted (b : TreeN) : F := L b * (q b * q b)

theorem emitted_factor (b : TreeN) : emitted b = rate b * (𝟙 + a b) := by
    have h : a b*a b + q b*q b = 𝟙 := rotor_unit b
    have g : q b*q b = 𝟙 + -(a b*a b) := by
        rw [← h,add_comm (a b*a b),add_assoc,add_neg_cancel,add_zero]
    unfold emitted rate
    rw [g]
    exact polyCheck_sound (ρ := lookup [L b,a b]) (show polyCheck
        (v0*(e1 + -(v1*v1))) (v0*(e1 + -v1)*(e1 + v1)) = true from by decide +kernel)

theorem emitted_bounds (b : TreeN) : 𝟙 ≤ emitted b ∧ emitted b ≤ oct*(𝟙+𝟙) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_bounds b
    have ha : 𝟘 ≤ a b := TreeR.le_of_lt (native_outlet_amplitude_pos b)
    have hr : 𝟘 ≤ rate b := TreeR.le_trans nn1 h₁
    rw [emitted_factor]
    constructor
    · have h := prod_le nn1 h₁ (c109_add_nonneg nn1 ha) (of_diff ha rfl : (𝟙 : F) ≤ 𝟙 + a b)
      rw [one_mul] at h
      exact h
    · exact prod_le hr h₂ (c109_add_nonneg nn1 nn1) (TreeR.add_le_add_left 𝟙 h₄)

/-- Inverse of the rescaled emitted fraction. -/
def share (b : TreeN) : F := ofQ (c109T b*c109T b) * recip b

theorem share_spec (b : TreeN) : share b * emitted b = 𝟙 := by
    unfold share emitted scaleArity
    rw [mul_mul_mul_comm,mul_comm (recip b),recip_sq,mul_one,← ofQ_mul,
        mul_comm (c109T b*c109T b),width_inverse,ofQ_one]

theorem share_bounds (b : TreeN) : 𝟘 ≤ share b ∧ share b ≤ 𝟙 := by
    have h : 𝟘 ≤ share b := c109_mul_nonneg
        (by rw [← ofQ_zero]; exact ofQ_le_ofQ (TOField.le_of_lt (TOField.mul_pos (c109_t_pos b) (c109_t_pos b))))
        (HeldRefinement.recip_nonneg b)
    refine ⟨h,?_⟩
    have g := TreeR.mul_le_mul_of_nonneg_left h (emitted_bounds b).1
    rw [mul_one,share_spec] at g
    exact g

/-- Exact normalized cost at every width. -/
theorem normalized_cost (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) (hu : r173RotationUnit u) (hv : ∀ j, r173RotationUnit (v j)) :
        cost p c b u x v n =
            (share b * (T b n * (rate b * rate b) + a b * (L b * chordSum u v n))) * D x := by
    have h := congrArg (fun z : F => share b * z) (scaled_cost p c b u x v n hu hv)
    change share b * (emitted b * cost p c b u x v n) = _ at h
    rw [← mul_assoc,share_spec,one_mul,← mul_assoc] at h
    exact h

theorem chord_nonneg (u : C) (v : TreeN → C) (n : TreeN) : 𝟘 ≤ chordSum u v n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons h n ih => exact c109_add_nonneg (norm_nonneg _) ih

theorem scaled_chord_nonneg (b : TreeN) (u : C) (v : TreeN → C) (n : TreeN) :
        𝟘 ≤ L b * chordSum u v n := by
    have h : (𝟘 : F) ≤ L b := by
        unfold scaleArity
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (TOField.mul_pos (c109_P_pos b) (c109_P_pos b)))
    exact c109_mul_nonneg h (chord_nonneg u v n)

/-- Corollary 11, both bounds, with no division and no order decision. -/
theorem two_sided (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) (hu : r173RotationUnit u) (hv : ∀ j, r173RotationUnit (v j)) :
        cost p c b u x v n ≤ (T b n * (oct*oct) + L b * chordSum u v n) * D x ∧
        (L b * chordSum u v n) * D x ≤ (oct*(oct*(𝟙+𝟙))) * cost p c b u x v n := by
    have hs := scaled_chord_nonneg b u v n
    obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_bounds b
    have ha : 𝟘 ≤ a b := TreeR.le_of_lt (native_outlet_amplitude_pos b)
    have hr : 𝟘 ≤ rate b := TreeR.le_trans nn1 h₁
    have ho : (𝟘 : F) ≤ oct := TreeR.le_trans hr h₂
    have hT := EarlyInlet.time_nonneg b n
    have hD : 𝟘 ≤ D x := norm_nonneg x
    have hA : 𝟘 ≤ T b n * (rate b * rate b) := c109_mul_nonneg hT (c109_mul_nonneg hr hr)
    have hB : 𝟘 ≤ a b * (L b * chordSum u v n) := c109_mul_nonneg ha hs
    have hX := c109_add_nonneg hA hB
    have right (y z : F) (h : y ≤ z) : y * D x ≤ z * D x := by
        rw [mul_comm y,mul_comm z]
        exact TreeR.mul_le_mul_of_nonneg_left hD h
    constructor
    · rw [normalized_cost p c b u x v n hu hv]
      apply right
      have g := prod_le (share_bounds b).1 (share_bounds b).2 hX (TreeR.le_refl _)
      rw [one_mul] at g
      apply TreeR.le_trans g
      apply TreeR.add_le_add
      · exact TreeR.mul_le_mul_of_nonneg_left hT (prod_le hr h₂ ho h₂)
      · have k := prod_le ha h₄ hs (TreeR.le_refl _)
        rw [one_mul] at k
        exact k
    · have k := prod_le nn1 h₃ hs (TreeR.le_refl (L b * chordSum u v n))
      rw [one_mul,mul_assoc] at k
      have k₂ := TreeR.mul_le_mul_of_nonneg_left ho (of_diff hA (add_comm _ _) :
          a b * (L b * chordSum u v n) ≤ T b n * (rate b * rate b) + a b * (L b * chordSum u v n))
      have k₃ := right _ _ (TreeR.le_trans k k₂)
      rw [mul_assoc oct,← scaled_cost p c b u x v n hu hv] at k₃
      have hc : 𝟘 ≤ cost p c b u x v n := by
          rw [normalized_cost p c b u x v n hu hv]
          exact c109_mul_nonneg (c109_mul_nonneg (share_bounds b).1 hX) hD
      have k₄ := prod_le (TreeR.le_trans nn1 (emitted_bounds b).1) (emitted_bounds b).2 hc
          (TreeR.le_refl (cost p c b u x v n))
      have k₅ := TreeR.mul_le_mul_of_nonneg_left ho k₄
      rw [mul_assoc oct (oct*(𝟙+𝟙))]
      exact TreeR.le_trans k₃ k₅

theorem emitted_limit : ConvergesTo emitted (oct*(𝟙+𝟙)) := by
    have h := TreeR.converges_mul rate_limit
        (TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) amplitude_limit)
    rw [show emitted = fun b => rate b * (𝟙 + a b) from funext emitted_factor]
    exact h

theorem inverse_limit {f g : TreeN → F} {w h : F} (hf : ConvergesTo f w)
        (hg : ∀ i, 𝟘 ≤ g i ∧ g i ≤ 𝟙) (he : ∀ i, g i * f i = 𝟙)
        (hh : 𝟘 ≤ h) (hh' : h ≤ 𝟙) (hw : h*w = 𝟙) : ConvergesTo g h := by
    intro k
    obtain ⟨j,hj⟩ := hf k
    refine ⟨j,fun i hi => ?_⟩
    obtain ⟨h₁,h₂⟩ := hj i hi
    have hn : 𝟘 ≤ g i * h := c109_mul_nonneg (hg i).1 hh
    have hE : (𝟘 : F) ≤ ofQ (eps k) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (eps_pos k))
    have hs : (g i * h) * ofQ (eps k) ≤ ofQ (eps k) := by
        have m := prod_le (hg i).1 (hg i).2 nn1 hh'
        rw [one_mul] at m
        have z := prod_le hn m hE (TreeR.le_refl (ofQ (eps k)))
        rw [one_mul] at z
        exact z
    have ea : (g i * h) * f i = h := by rw [mul_right_comm,he,one_mul]
    have eb : (g i * h) * w = g i := by rw [mul_assoc,hw,mul_one]
    constructor
    · have z := TreeR.mul_le_mul_of_nonneg_left hn h₂
      rw [eb,left_distrib,ea] at z
      exact TreeR.le_trans z (TreeR.add_le_add_left _ hs)
    · have z := TreeR.mul_le_mul_of_nonneg_left hn h₁
      rw [ea,left_distrib,eb] at z
      exact TreeR.le_trans z (TreeR.add_le_add_left _ hs)

/-- Corollary 11, normalized limit. The factor `h` is one sixteenth. -/
theorem normalized_limit (p : N) (c : SixArm.Site) (u x : C)
        (v : TreeN → TreeN → C) (n : TreeN → TreeN) (τ σ : F)
        (hu : r173RotationUnit u) (hv : ∀ b j, r173RotationUnit (v b j))
        (ht : ConvergesTo (fun b => T b (n b)) τ)
        (hd : ConvergesTo (fun b => L b * chordSum u (v b) (n b)) σ) :
        ∃ h : F, h*(oct*(𝟙+𝟙)) = 𝟙 ∧
            ConvergesTo (fun b => cost p c b u x (v b) (n b))
                ((h*(τ*(oct*oct) + σ)) * D x) := by
    have e16 : (oct*(𝟙+𝟙) : F) = ofQ sixteenQ := by
        exact TreeR.limit_unique emitted_limit (by
            have h := native_scaled_emission_limit
            have g : emitted = fun b => L b*(𝟙 + -nativeOutletSurvival b) := by
                funext b
                unfold emitted
                rw [cl104_beta_sq_rational,native_outlet_emission_factor]
            rw [g]
            exact h)
    have hp : (𝟘 : QStar) < sixteenQ := by decide +kernel
    let h : F := ofQ (inv sixteenQ)
    have hw : h*(oct*(𝟙+𝟙)) = 𝟙 := by
        rw [e16]
        change ofQ (inv sixteenQ) * ofQ sixteenQ = 𝟙
        rw [← ofQ_mul,mul_comm (inv sixteenQ),TField.mul_inv_cancel _ (fun e => TOField.ne_of_lt hp e.symm),ofQ_one]
    have h0 : 𝟘 ≤ h := by
        change (𝟘 : F) ≤ ofQ _
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hp))
    have h1 : h ≤ 𝟙 := by
        have z := TreeR.mul_le_mul_of_nonneg_left h0
            (TreeR.le_trans (emitted_bounds TreeN.zero).1 (emitted_bounds TreeN.zero).2)
        rw [mul_one,hw] at z
        exact z
    refine ⟨h,hw,?_⟩
    have hj := inverse_limit emitted_limit share_bounds share_spec h0 h1 hw
    have g := TreeR.converges_mul (TreeR.converges_mul hj
        (TreeR.converges_add (TreeR.converges_mul ht (TreeR.converges_mul rate_limit rate_limit))
            (TreeR.converges_mul amplitude_limit hd))) (omegaRealConverges_constant (D x))
    rw [one_mul] at g
    rw [funext (fun b => normalized_cost p c b u x (v b) (n b) hu (hv b))]
    exact g

end CNNA.SeriesD2Normal
