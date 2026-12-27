import InternalWindow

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

theorem phase_real_nonzero (k : TreeN) : (z (k+k)).1 ≠ 𝟘 := by
    cases k with
    | nil =>
        have hz : z (o+o) = r173RotationOne := phase_power apparatus.out o
        change (z (o+o)).1 ≠ 𝟘
        rw [hz]
        change (𝟙 : F) ≠ 𝟘
        intro he
        have h0 : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
        rw [he] at h0
        exact TreeR.lt_irrefl _ h0
    | cons h k =>
        cases h
        intro e
        change (z (s k+s k)).1 = 𝟘 at e
        have hn := observable_lag (k+s k)
        change (z ((s k+s k)+(s k+s k))).2 + (z ((s k+s k)+(s k+s k))).2 ≠ 𝟘 at hn
        rw [orbit_add (s k+s k),r173RotationMul] at hn
        dsimp only at hn
        rw [e,zero_mul,mul_zero,zero_add,zero_add] at hn
        exact hn rfl

theorem lit (k : TreeN) : lobe k ≠ 𝟘 ∧ otherLobe k ≠ 𝟘 := by
    have e : lobe k * otherLobe k = (z (k+k)).1 := by
        rw [orbit_add,lobe,otherLobe,r173RotationMul]
        dsimp only
        let X := PE.var o
        let Y := PE.var u
        exact polyCheck_sound (lookup [(z k).1,(z k).2]) (show polyCheck
            ((X+Y)*(X + -Y)) (X*X + -(Y*Y)) = true from by decide +kernel)
    constructor
    · intro h
      rw [h,zero_mul] at e
      exact phase_real_nonzero k e.symm
    · intro h
      rw [h,mul_zero] at e
      exact phase_real_nonzero k e.symm

theorem dark (k n j : TreeN) (b : Bool) (a : j ≠ n) (d : j ≠ s n) :
    D (world p k n) b j = 𝟘 :=
    (ledger_support p g u rfl (TreeN.zero_le u) (lobe k) (otherLobe k) b n).2.2 j a d

private theorem inv_neg {a : F} (h : a ≠ 𝟘) : -a ≠ 𝟘 := by
    intro e
    have he := congrArg Neg.neg e
    rw [neg_neg,neg_zero] at he
    exact h he

theorem two_hits (k n : TreeN) (b : Bool) : mark p (world p k n) b n := by
    have hc : c ≠ 𝟘 := by
        intro e
        have h : c < 𝟘 := site_bounds.2.1
        rw [e] at h
        exact TreeR.lt_irrefl _ h
    have ht := TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hc hc) hc
    obtain ⟨hl,hr,_⟩ := ledger_support p g u rfl (TreeN.zero_le u) (lobe k) (otherLobe k) b n
    change trace p g u _ _ b (four+n) n ≠ 𝟘 ∧ trace p g u _ _ b (four+n) (s n) ≠ 𝟘
    rw [hl,hr]
    cases b
    · exact ⟨TreeR.mul_ne_zero' (inv_neg hc) (lit k).1,TreeR.mul_ne_zero' ht (lit k).1⟩
    · exact ⟨inv_neg (TreeR.mul_ne_zero' (inv_neg hc) (lit k).2),
        inv_neg (TreeR.mul_ne_zero' ht (lit k).2)⟩

theorem adjacent_unique (n j : TreeN) (h : j ≠ n → j ≠ s n → False)
    (r : s j ≠ n → s j ≠ s n → False) : j = n := by
    rcases TreeN.lt_or_eq_or_gt j n with l | e | t
    · exact False.elim (h (TreeN.ne_of_lt l) (TreeN.ne_of_lt (TreeN.lt_trans l (TreeN.lt_succ_self _))))
    · exact e
    · exact False.elim (r (Ne.symm (TreeN.ne_of_lt (TreeN.lt_trans t (TreeN.lt_succ_self _))))
        (fun a => TreeN.ne_of_lt t (TreeN.succ_injective a).symm))

theorem locate (k n j : TreeN) (b : Bool) : mark p (world p k n) b j ↔ j = n := by
    constructor
    · intro h
      exact adjacent_unique n j (fun f r => h.1 (dark p k n j b f r))
        (fun f r => h.2 (dark p k n (s j) b f r))
    · intro e
      rw [e]
      exact two_hits p k n b

theorem lock (k n i j : TreeN) (b d : Bool)
    (l : mark p (world p k n) b i) (r : mark p (T (world p k n)) d j) :
    j = s i ∧ localPart p (T (world p k n)) j = T (localPart p (world p k n) i) := by
    have hi := (locate p k n i b).mp l
    have hj := (locate p k (s n) j d).mp r
    rw [hi,hj]
    exact ⟨rfl,shift_part p _ n⟩

end CNNA.JointTransport
