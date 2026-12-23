import Unit15SPilot
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink CNNA.PaperEPilot CNNA.PaperELive
open CNNA.PaperEAction (fourTicks)
namespace CNNA.PaperEUnit.Source
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "diff" => omegaHaarCompletion_difference
local notation "two" => s u
local notation "three" => s (s u)
local notation "four" => fourTicks
local notation "ZC" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 670000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

def loaded (k : TreeN) : Coupled p :=
  (⟨pilot p k,[],load p g n⟩,PaperESource.start m q n)

def pairOut (x : Coupled p) := tape p c (tick m g K x).2 o
def newest (x : Coupled p) := atAge p g (debit m g K x).1.past o

theorem same_load (i j : TreeN) :
    (loaded m g q n i).1.past = (loaded m g q n j).1.past ∧
    (loaded m g q n i).1.free = (loaded m g q n j).1.free ∧
    (loaded m g q n i).2 = (loaded m g q n j).2 := ⟨rfl,rfl,rfl⟩

theorem one_packet (hn : lt o n) : tape p c (step m (PaperESource.start m q n)) o = q :=
  (PaperESource.emitted m q hn).trans (turn_zero q)

theorem one_loaded (hn : lt o n) (k : TreeN) :
    newest m g K (loaded m g q n k) = contact p g K (stimulus k) (V p g) ∧
    pairOut m g K (loaded m g q n k) =
     tape p c (switch m (PaperESource.start m q n)
      (lamp p g (contact p g K (stimulus k) (V p g)))) o := by
  cases n with
  | nil => exact False.elim (TreeN.not_lt_zero _ hn)
  | cons h n =>
    cases h
    rw [show stimulus k = bias p (pilot p k) from (law p k).symm]
    exact ⟨rfl,rfl⟩

theorem equations (hn : lt o n) (hK : 𝟘 ≤ K) (h4 : 𝟙 ≤ K*stimulus four) :
    (newest m g K (loaded m g q n u) = V p g ∧
     newest m g K (loaded m g q n four) = R p g u) ∧
    (pairOut m g K (loaded m g q n u) = ZC ∧
     pairOut m g K (loaded m g q n four) = q) := by
  have hd := TreeR.mul_le_mul_of_nonneg_left hK (nonpositive pilot_dark.2.1)
  rw [mul_zero] at hd
  obtain ⟨a,b⟩ := one_loaded m g K q n hn u
  obtain ⟨d,e⟩ := one_loaded m g K q n hn four
  rw [a,b,d,e,contact_ready p g K _ hd,contact_fire p g K _ h4,lamp_ready,lamp_record,
      PaperEPilot.empty,PaperEPilot.full,tape_initial,one_packet m q n hn]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem selected (hn : lt four n) (hk : ofQ (gain n) ≤ K) :
    pairOut m g K (loaded m g q n u) = ZC ∧ pairOut m g K (loaded m g q n four) = q := by
  have hh := (gain_iff n K).mp hk
  exact (equations m g K q n (TreeN.lt_of_le_of_lt (TreeN.zero_le _) hn) hh.1
    ((hh.2 _ hn).1 cut4)).2

end CNNA.PaperEUnit.Source
