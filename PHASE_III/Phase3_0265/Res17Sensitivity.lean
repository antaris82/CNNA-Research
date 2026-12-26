import Phase3_0265.Res17Infinite
import Phase3_0265.SingleWorld

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (control feed stationary)
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "Y" => ffLateralOut p c.g.second
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => LoadedContact.pulse p c
local notation "A" => omegaHaarCompletion_add
local notation "M" => omegaHaarCompletion_reminimize
local notation "D" => FullReturn.inletCut c.toPorts
local notation "Z" => omegaHaarCompletion_zero
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

local notation "δ" => drive p c.toPorts b
local notation "σ" => cl104A b
local notation "β" => cl104Beta b
local notation "Y₊" => extend p c

def outputGap (x y : V p) : F :=
    (H x + -H y)*(H x + -H y) + (R x + -R y)*(R x + -R y)

theorem gap_identity (x y : V p) :
    outputGap p c (G x) (G y) =
        (δ (P x) + -δ (P y))*(δ (P x) + -δ (P y)) + (I x + -I y)*(I x + -I y) := by
    obtain ⟨_,hfx,hbx⟩ := round_reads p c.toPorts b (P x)
    obtain ⟨_,hfy,hby⟩ := round_reads p c.toPorts b (P y)
    have hb : H (G x) + -H (G y) =
        σ*(δ (P x) + -δ (P y)) + -(β*(I x + -I y)) := by
        rw [step,step,hbx,hby,(preserve p c x).2.1,(preserve p c y).2.1,
            left_distrib,left_distrib,mul_neg,mul_neg,neg_add,neg_add,add_add_add_comm]
    have hf : R (G x) + -R (G y) =
        β*(δ (P x) + -δ (P y)) + σ*(I x + -I y) := by
        rw [step,step,hfx,hfy,(preserve p c x).2.1,(preserve p c y).2.1,
            left_distrib,left_distrib,mul_neg,mul_neg,neg_add,add_add_add_comm]
    rw [outputGap,hb,hf,phase_energy]

theorem late_sensitivity (r u t : F) (z : V p) (d l j : TreeN) (hd : d <ₚ l) (hj : l ≤ₚ j) :
    let y := Q r u t d
    let x := Y₊ y z l
    B p (W j) z * B p (W j) z ≤ outputGap p c (O x (s (s j))) (O y (s (s j))) := by
    intro y x
    have hs : I (O y (s j)) = 𝟘 := by
        rw [arrival]
        unfold y
        rw [LoadedContact.feed_read,
            cl104_gWWne p c.g.second j d (Ne.symm (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le hd hj))),
            mul_zero]
    have hx : I (O x (s j)) = B p (W j) z := extend_pulse p c b r u t z d l j hd hj
    rw [orbit_succ,orbit_succ p c b y,gap_identity,hx,hs,neg_zero,add_zero]
    have hh := TreeR.add_le_add_right (B p (W j) z * B p (W j) z)
        (c109_mul_self_nonneg (δ (P (O x (s j))) + -δ (P (O y (s j)))))
    rwa [zero_add] at hh

end CNNA.Radiative
