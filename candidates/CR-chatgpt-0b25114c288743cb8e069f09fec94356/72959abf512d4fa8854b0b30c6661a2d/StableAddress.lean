import ExteriorRead

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

local notation "h2" => ofQ (eps (K := QStar) u)
local notation "peak" => (level+level)+(level+level)

theorem level_exact : level+level = (c*c*c)*(c*c*c) := by
    rw [level,← left_distrib,half_read]

theorem level_positive : (𝟘 : F) < level := by
    have hc : (𝟘 : F) < -(c*c*c) := by
        have hn : c < 𝟘 := site_bounds.2.1
        have hh := TreeR.add_lt_add_right (-c) hn
        rw [add_neg_cancel,zero_add] at hh
        have e := TreeR.mul_pos (TreeR.mul_pos hh hh) hh
        rw [neg_mul,mul_neg c c,neg_neg,mul_neg] at e
        exact e
    have he := TreeR.mul_pos hc hc
    rw [neg_mul,mul_neg,neg_neg] at he
    have hp : (𝟘 : F) < h2 := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    exact TreeR.mul_pos hp he

theorem strength (k : TreeN) :
    lobe k*lobe k + otherLobe k*otherLobe k = 𝟙+𝟙 := by
    have hu : (z k).1*(z k).1+(z k).2*(z k).2 = 𝟙 := phase_unit apparatus.out k
    rw [← hu]
    let X := PE.var o
    let Y := PE.var u
    exact polyCheck_sound (lookup [(z k).1,(z k).2]) (show polyCheck
        ((X+Y)*(X+Y)+(X + -Y)*(X + -Y)) ((X*X+Y*Y)+(X*X+Y*Y)) = true from by decide +kernel)

private theorem paired (k : TreeN) (v : F) :
    (v*lobe k)*(v*lobe k)+(-(v*otherLobe k))*(-(v*otherLobe k)) = v*v+v*v := by
    have h (a : F) : (v*a)*(v*a) = v*v*(a*a) := by
        rw [← mul_assoc,mul_right_comm v a v,mul_assoc (v*v)]
    rw [neg_mul,mul_neg,neg_neg,h,h,← left_distrib,strength,left_distrib,mul_one]

theorem amplitudes (k n : TreeN) :
    intensity p (world p k n) (world p k n) n = c*c+c*c ∧
    intensity p (world p k n) (world p k n) (s n) = peak := by
    have h (b : Bool) := ledger_support p g u rfl (TreeN.zero_le u) (lobe k) (otherLobe k) b n
    let r := trace p g u (lobe k) (otherLobe k)
    change r false (four+n) n*r false (four+n) n + r true (four+n) n*r true (four+n) n = _ ∧
        r false (four+n) (s n)*r false (four+n) (s n) +
        r true (four+n) (s n)*r true (four+n) (s n) = _
    unfold r
    rw [(h false).1,(h true).1,(h false).2.1,(h true).2.1,level_exact]
    constructor
    · have a := paired k (-c)
      rw [neg_mul c (-c),mul_neg c c,neg_neg] at a
      exact a
    · exact paired k (c*c*c)

theorem head_margin : peak ≤ c*c+c*c := by
    rw [level_exact]
    have hn : c < 𝟘 := site_bounds.2.1
    have hh := TreeR.add_lt_add_right (-c) hn
    rw [add_neg_cancel,zero_add] at hh
    have h1 : -c ≤ (𝟙 : F) := by
        have h := TreeR.add_lt_add_right ((𝟙 : F)+ -c) site_bounds.1
        rw [← add_assoc,neg_add_cancel,zero_add,add_comm 𝟙,← add_assoc,add_neg_cancel,zero_add] at h
        exact TreeR.le_of_lt h
    have h2' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hh) h1
    rw [mul_one,neg_mul,mul_neg,neg_neg] at h2'
    have h3 := TreeR.le_trans h2' h1
    have h4 := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg c) h3
    rw [mul_one] at h4
    have h5 := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg c) (TreeR.le_trans h4 h3)
    rw [mul_one] at h5
    simp only [mul_assoc] at h5 ⊢
    exact TreeR.add_le_add h5 h5

theorem stable (k n j : TreeN) (x y : H) (hx : E x < level) (hy : E y < level) :
    detected p (A (world p k n) x) (A (world p k n) y) j ↔ j = n := by
    let w := world p k n
    have outside (i : TreeN) (a : i ≠ n) (d : i ≠ s n) :
        ¬ level < intensity p (A (world p k n) x) (A (world p k n) y) i := by
        rw [intensity,read_add,read_add,dark p k n i false a d,dark p k n i true a d,
            zero_add,zero_add]
        exact TreeR.not_lt_of_le (TreeR.le_of_lt (exterior_small p x y hx hy i))
    constructor
    · intro h
      exact adjacent_unique n j (fun a d => outside j a d h.1) (fun a d => outside (s j) a d h.2)
    · intro e
      rw [e]
      have a := amplitudes p k n
      refine ⟨survives p x y w n hx hy ?_,survives p x y w (s n) hx hy ?_⟩
      · unfold w
        rw [a.1]
        exact head_margin
      · unfold w
        rw [a.2]
        exact TreeR.le_refl _

def birth (k : TreeN) := incoming p k

theorem uniform (k n j : TreeN) (x y : H) (hx : E x < level) (hy : E y < level) :
    detected p (W (A (birth p k) x) (four+n)) (W (A (birth p k) y) (four+n)) j ↔ j = n := by
    rw [ff_drp_protected_rounds_add,ff_drp_protected_rounds_add]
    apply stable p k n j
    · rw [ff_drp_protected_rounds_energy p g rfl]
      exact hx
    · rw [ff_drp_protected_rounds_energy p g rfl]
      exact hy

end CNNA.JointTransport
