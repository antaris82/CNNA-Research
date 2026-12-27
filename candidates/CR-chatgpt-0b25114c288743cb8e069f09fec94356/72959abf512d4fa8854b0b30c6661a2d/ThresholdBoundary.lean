import StarPeriodTest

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
local notation "v" => (c*c*c)
local notation "S" => omegaHaarCompletion_scale p

def errorTap (b : Bool) (a : F) := S a (ffDRPRegisterPacket p g b four)

theorem at_one (b : Bool) (a : F) : D (errorTap p b a) b u = a := by
    change h2 * B (ffDRPRegisterPacket p g b four) (S a (ffDRPRegisterPacket p g b four)) = a
    rw [omegaHaarCompletion_pair_scale_right,packet_size,left_distrib,mul_one,half_read]

theorem tap_energy (b : Bool) (a : F) :
    E (errorTap p b a) = a*a + a*a := by
    rw [errorTap,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,packet_size,left_distrib,mul_one,left_distrib]

theorem half_power : (h2*v)*(h2*v)+(h2*v)*(h2*v) = level := by
    rw [← left_distrib,← left_distrib h2 v v,half_read,mul_assoc]
    rfl

theorem weak_slot : D (world p o o) false u = v ∧ D (world p o o) true u = -v := by
    have e : z o = r173RotationOne := phase_power apparatus.out o
    have h : lobe o = 𝟙 := by
        rw [lobe,e]
        exact add_zero _
    have r : otherLobe o = 𝟙 := by
        rw [otherLobe,e]
        change (𝟙 : F) + -𝟘 = 𝟙
        rw [neg_zero,add_zero]
    have w (b : Bool) := (ledger_support p g u rfl (TreeN.zero_le u) (lobe o) (otherLobe o) b o).2.1
    refine ⟨(w false).trans ?_,(w true).trans ?_⟩
    · change v * lobe o = v
      rw [h,mul_one]
    · change -(v * otherLobe o) = -v
      rw [r,mul_one]

theorem tight_pair :
    ∃ x y : H, E x = level ∧ E y = level ∧
        ∀ t, ¬ detected p (W (A (world p o o) x) t) (W (A (world p o o) y) t) t := by
    let a := h2*v
    let x := errorTap p false (-a)
    let y := errorTap p true a
    let w := world p o o
    refine ⟨x,y,?_,(tap_energy p true a).trans half_power,?_⟩
    · unfold x
      rw [tap_energy,neg_mul,mul_neg,neg_neg]
      exact half_power
    have h : a+a = v := by
        unfold a
        rw [← left_distrib,half_read]
    have hl : D (A w x) false u = a := by
        rw [read_add,at_one, (show D w false u = v from (weak_slot p).1),← h,add_assoc,add_neg_cancel,add_zero]
    have hr : D (A w y) true u = -a := by
        rw [read_add,at_one, (show D w true u = -v from (weak_slot p).2),← h,neg_add,add_assoc,neg_add_cancel,add_zero]
    intro t ht
    have hm := ht.2
    have hu : s t = t+u := by rw [TreeN.add_comm]; rfl
    rw [hu,intensity,old_read,old_read,hl,hr,neg_mul,mul_neg,neg_neg] at hm
    have e : a*a+a*a = level := half_power
    rw [e] at hm
    exact TreeR.lt_irrefl _ hm

end CNNA.JointTransport
