import Unit15TRotatePower
import PhaseRead
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Transport
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)
local notation "M" => r169Frame

namespace Orbit
open LocalStar.Rootless.PortBridge CNNA.PaperETemporal
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant

theorem cosine_strict (k : TreeN) :
    𝟘 < (z (s k)).1*(z (s k)).1 ∧ (z (s k)).1*(z (s k)).1 < 𝟙 := by
    have hc : (phaseOrbit (s k)).1 ≠ 𝟘 := by
        intro e
        have h : (z (s k)).1 = 𝟘 := (congrArg ofQ e).trans ofQ_zero
        apply observable_lag k
        rw [orbit_add]
        dsimp only [r173RotationMul]
        rw [h,zero_mul,mul_zero,add_zero,add_zero]
    have hs := second_ne apparatus.out k
    have hx := TreeR.ofQ_lt_ofQ (mul_self_pos hc)
    have hy := TreeR.ofQ_lt_ofQ (mul_self_pos hs)
    rw [ofQ_zero,ofQ_mul] at hx hy
    refine ⟨hx,?_⟩
    have h : 𝟘 < (z (s k)).2*(z (s k)).2 := by
        let x := ofQ (phaseOrbit (s k)).2
        change 𝟘 < x*r162SqrtSevenReal*(x*r162SqrtSevenReal)
        rw [mul_mul_mul_comm]
        exact TreeR.mul_pos hy (TreeR.mul_pos r162SqrtSevenReal_pos r162SqrtSevenReal_pos)
    have hu : (z (s k)).1*(z (s k)).1 + (z (s k)).2*(z (s k)).2 = 𝟙 := phase_unit apparatus.out (s k)
    have hl := TreeR.add_lt_add_right ((z (s k)).1*(z (s k)).1) h
    rwa [zero_add,add_comm ((z (s k)).2*_ ),hu] at hl

theorem repeated_strict {x : F} (h : 𝟘 < x ∧ x < 𝟙) (n : TreeN) :
    𝟘 < repeatProduct x (s n) ∧ repeatProduct x (s n) < 𝟙 := by
    induction n with
    | nil =>
        change 𝟘 < x*𝟙 ∧ x*𝟙 < 𝟙
        rwa [mul_one]
    | cons i n ih =>
        cases i
        have hr := TreeR.mul_lt_mul_of_pos_left h.1 ih.2
        rw [mul_one] at hr
        exact ⟨TreeR.mul_pos h.1 ih.1,TreeR.lt_trans hr h.2⟩

theorem between {a b : F} (h : a+b=𝟙) (g : 𝟘 < b ∧ b < 𝟙) : 𝟘 < a ∧ a < 𝟙 := by
    have hl := TreeR.add_lt_add_right (-b) g.2
    have hu := TreeR.add_lt_add_right a g.1
    rw [← h,add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hl
    rw [zero_add,add_comm b a,h] at hu
    exact ⟨hl,hu⟩

theorem never_full (n k : TreeN) :
    let x := (scan p g (s n) id ∘ power p (s n) (s k)) (supply p (R p g) 𝟙 𝟘 (s n) 𝟙)
    𝟘 < meter p g (s n) x ∧ meter p g (s n) x < 𝟙 :=
    between (ready_meter p g (s n) (s k)) (repeated_strict (cosine_strict k) n)

end Orbit
end CNNA.PaperEUnit.Transport
