import ThresholdBoundary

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

private theorem same_sine (k l : TreeN) (e : (z (k+k)).2 = (z (l+l)).2)
    (h : (z (k+k)).1 + (z (l+l)).1 ≠ 𝟘) : k = l := by
    let x := (z (k+k)).1
    let y := (z (l+l)).1
    have hu : x*x+(z (k+k)).2*(z (k+k)).2 = 𝟙 := phase_unit apparatus.out _
    have hv : y*y+(z (l+l)).2*(z (l+l)).2 = 𝟙 := phase_unit apparatus.out _
    rw [e] at hu
    have hs : x*x = y*y := CRing.add_right_cancel (hu.trans hv.symm)
    have hm : (x+y)*x = (x+y)*y := by
        rw [right_distrib,right_distrib,hs,mul_comm y x,add_comm]
    exact phase_injective k l (Prod.ext (TreeR.mul_left_cancel_of_ne h hm) e)

theorem sine_injective (k l : TreeN) (e : (z (k+k)).2 = (z (l+l)).2) : k = l := by
    have hn (t : TreeN) (ht : k+l = s t) : k = l := by
        apply same_sine k l e
        intro h
        have q := observable_lag t
        have r : k+l+(k+l) = k+k+(l+l) := by
            rw [TreeN.add_assoc,← TreeN.add_assoc l k l,TreeN.add_comm l k,
                TreeN.add_assoc k l l,← TreeN.add_assoc]
        rw [← ht,r,orbit_add (k+k),r173RotationMul] at q
        dsimp only at q
        rw [e,mul_comm _ (z (l+l)).1,← right_distrib,add_comm (z (l+l)).1,h,zero_mul,zero_add] at q
        exact q rfl
    cases k with
    | nil =>
        cases l with
        | nil => rfl
        | cons a l =>
            cases a
            exact hn l rfl
    | cons a k =>
        cases a
        exact hn (k+l) rfl

theorem lobe_squares (k : TreeN) :
    lobe k*lobe k = 𝟙+(z (k+k)).2 ∧ otherLobe k*otherLobe k = 𝟙 + -(z (k+k)).2 := by
    have h : (z k).1*(z k).1+(z k).2*(z k).2 = 𝟙 := phase_unit apparatus.out _
    rw [← h,orbit_add]
    let X := PE.var o
    let Y := PE.var u
    let f := lookup [(z k).1,(z k).2]
    constructor
    · exact polyCheck_sound f (show polyCheck ((X+Y)*(X+Y)) ((X*X+Y*Y)+(Y*X+X*Y)) = true
        from by decide +kernel)
    · exact polyCheck_sound f (show polyCheck ((X + -Y)*(X + -Y)) ((X*X+Y*Y) + -(Y*X+X*Y)) = true
        from by decide +kernel)

theorem energy_index (k l n m : TreeN) (b : Bool) :
    E (slice p (world p k n) b) = E (slice p (world p l m) b) ↔ k = l := by
    let gain := ffDRPRecordGain g u
    have hn : gain ≠ 𝟘 := by
        intro he
        have h : (𝟘 : F) < gain := site_gain.2
        rw [he] at h
        exact TreeR.lt_irrefl _ h
    have lane (r j : TreeN) :
        E (slice p (world p r j) false) = gain*(𝟙+(z (r+r)).2) ∧
        E (slice p (world p r j) true) = gain*(𝟙 + -(z (r+r)).2) := by
        rw [← (lobe_squares r).1,← (lobe_squares r).2]
        exact ff_drp_source_calibrated_register_energy p g rfl u (TreeN.zero_le u)
            (lobe r) (otherLobe r) j
    cases b
    · rw [(lane k n).1,(lane l m).1]
      constructor
      · exact fun h => sine_injective k l (CRing.add_left_cancel (TreeR.mul_left_cancel_of_ne hn h))
      · intro h
        rw [h]
    · rw [(lane k n).2,(lane l m).2]
      constructor
      · intro h
        have q := congrArg Neg.neg (CRing.add_left_cancel (TreeR.mul_left_cancel_of_ne hn h))
        rw [neg_neg,neg_neg] at q
        exact sine_injective k l q
      · intro h
        rw [h]

theorem own_state (k l n m : TreeN) (b : Bool) :
    slice p (world p k n) b = slice p (world p l m) b ↔ k = l ∧ n = m := by
    constructor
    · intro h
      have e := (internal_address p k n n b).mpr rfl
      rw [h] at e
      exact ⟨(energy_index p k l n m b).mp (congrArg E h),(internal_address p l m n b).mp e⟩
    · rintro ⟨h,r⟩
      rw [h,r]

theorem other_from_one (k l n m : TreeN) (b : Bool)
    (h : slice p (world p k n) b = slice p (world p l m) b) :
    world p k n = world p l m := by
    obtain ⟨e,q⟩ := (own_state p k l n m b).mp h
    rw [e,q]

end CNNA.JointTransport
