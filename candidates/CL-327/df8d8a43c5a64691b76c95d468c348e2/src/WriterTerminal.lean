import PhaseRows
import RadiativeTerminal
import Live14Samples

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELimit CNNA.PaperEPrototype CNNA.PaperETemporal
open CNNA.PaperELive
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open LocalStar.Rootless.PortBridge
namespace CNNA.RadiativeBridge
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def lateB (p : N) (k : TreeN) := (writePair p (turn ideal k) (s two)).1

def earlyB (p : N) (k : TreeN) := (writePair p (turn ideal k) two).1

theorem weighted_late (p : N) (k : TreeN) :
    lateB p k * lateB p k * (𝟙+𝟙) = ofQ lateQ*((G+G)*eval (counterWeight k)) := by
    have h := (CNNA.PaperETrain.prices p ideal k true).2.2.2
    rw [calibrated_deposit] at h
    exact h

theorem weighted_early (p : N) (k : TreeN) :
    earlyB p k * earlyB p k * (𝟙+𝟙) = ofQ earlyQ*((G+G)*eval (counterWeight k)) := by
    have h := (CNNA.PaperETrain.prices p ideal k true).2.2.1
    rw [calibrated_deposit] at h
    exact h

theorem late_unequal (p : N) : lateB p u * lateB p u ≠ lateB p two * lateB p two := by
    intro he
    have hh := weighted_late p u
    rw [he,weighted_late] at hh
    have hp : (𝟘 : F) < ofQ lateQ := by
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ splitQ_pos.2
    have hg : (𝟘 : F) < G+G := CNNA.Elastic.sum_pos site_gain.2 site_gain.2
    have hn : (ofQ lateQ : F) ≠ 𝟘 := by
      intro he; rw [he] at hp; exact TreeR.lt_irrefl _ hp
    have hm : (G+G : F) ≠ 𝟘 := by
      intro he; rw [he] at hg; exact TreeR.lt_irrefl _ hg
    have ha := TreeR.mul_left_cancel_of_ne hn hh
    have hb := TreeR.mul_left_cancel_of_ne hm ha
    exact counter_distinct hb.symm

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "O" => CNNA.Radiative.orbit p c b
local notation "P" => CNNA.LoadedContact.pulse p c

theorem no_fixed_late (r v pilot a : F) (hr : r ≠ 𝟘) (hv : v ≠ 𝟘)
    (d e n m : TreeN) :
    ¬ (B p L (O (P r pilot (a*lateB p u) d) (s (s d)+n)) = 𝟘 ∧
       B p L (O (P v pilot (a*lateB p two) e) (s (s e)+m)) = 𝟘) := by
    intro hh
    exact late_unequal p (fixed_control p c b r v pilot a (lateB p u) (lateB p two)
      hr hv d e n m hh.1 hh.2)

end CNNA.RadiativeBridge
