import EntranceTest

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

theorem no_elapsed_from_strip (k : TreeN) (read : List (F × F) → TreeN) :
    ¬ ∀ n j, mark p (world p k n) false j → read (strip p (world p k n) j) = n := by
    intro h
    have a := h o o (two_hits p k o false)
    have b := h u u (two_hits p k u false)
    rw [full_strip] at a b
    exact TreeN.ne_of_lt (TreeN.zero_lt_succ _) (a.symm.trans b)

theorem no_elapsed_with_initial (x : H) (i : TreeN)
    (read : List (F × F) → List (F × F) → TreeN) :
    ¬ ∀ t, read (strip p x i) (strip p (W x t) (t+i)) = t := by
    intro h
    have a := h o
    have b := h u
    rw [old_strip] at a b
    exact TreeN.ne_of_lt (TreeN.zero_lt_succ _) (a.symm.trans b)

end CNNA.JointTransport
