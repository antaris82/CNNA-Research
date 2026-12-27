import Phase3_0271.TrainClock
import Phase3_0267.CausalRead

/-! Addressed signed transport. The leading centre names a two-mode packet.
Tree height and delayed writer round are distinct native quantities. -/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open LocalStar.Rootless.CausalRead
namespace CNNA.PaperETrain

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "L" => TreeN.PathLE
local notation "D" => ffDRPRecordCoordinates
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Burst" => ffDRPBurstAge
local notation "B" => omegaHaarCompletion_pair

variable (p : N) (q : C)

def observed (n k : TreeN) (e i : Bool) (j : TreeN) :=
  D p g (state p q n (contact k e + j)) i j

theorem origin (n k : TreeN) (e i : Bool) (j : TreeN) :
    observed p q n k e i j = ffDRPSourceCoordinate p g
      (state p q n (if e then s (s (tick k)) else s (s (s (tick k))))) i := by
  unfold observed state
  rw [TreeN.add_comm]
  cases e
  · exact read_after_write p g rfl u _ i (s (s (s (tick k)))) j
  · exact read_after_write p g rfl u _ i (s (s (tick k))) j

theorem addressed {n k : TreeN} (hk : L (s k) n) (e i : Bool) (j : TreeN) :
    observed p q n k e i j =
      MemoryTrain.channel (token p q k (if e then two else s two)) i := by
  cases e
  · exact (contacts p q hk i j).2.2.2
  · exact (contacts p q hk i j).2.2.1

theorem calibrated {n k : TreeN} (hk : L (s k) n) (e i : Bool) (j : TreeN) :
    observed p q n k e i j =
      fresh p g u (turn q k).1 (-(turn q k).2) i (if e then two else s two) := by
  rw [addressed p q hk,signed]

theorem two_modes (x : V p) (i : Bool) (j : TreeN) :
    D p g x i j =
      ofQ (eps (K := QStar) u) * (B p (ffDRPRegisterMode p g i (Burst j)) x +
        B p (ffDRPRegisterMode p g i (s (Burst j))) x) := by
  rw [read_address,ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left]

theorem lead_depth (j : TreeN) : Burst j = (j+j)+two := by
  have he := age_add o j
  rw [TreeN.add_zero] at he
  exact he

theorem second_center (i : Bool) (j : TreeN) :
    center g i (s (Burst j)) = omegaStep o (lead g i j) o :=
  center_step _ _ _

/-- A fixed delay changes the address by two edges per writer round.
    The equality of signed coordinates is valid even for a silent row. -/
theorem along (n k : TreeN) (e i : Bool) (j a : TreeN) :
    let x := lead g i j
    let y := lead g i (a+j)
    observed p q n k e i (a+j) = observed p q n k e i j ∧
    omegaHeight o y + -omegaHeight o x = TreeZ.ofN (a+a) ∧
    omegaComputedDistance x y = a+a ∧ defect x y = 𝟘 := by
  have h := transport p g rfl u (AutonomousWrites.start p g u (program p q n)) i j
    (contact k e + j) a
  rw [← TreeN.add_assoc,TreeN.add_comm a (contact k e),TreeN.add_assoc] at h
  exact h

theorem opposite {n k l : TreeN} (hk : L (s k) n) (hl : L (s l) n)
    (e f : Bool) (a b : TreeN) :
    observed p q n k e false a = MemoryTrain.channel (token p q k (if e then two else s two)) false ∧
    observed p q n l f true b = MemoryTrain.channel (token p q l (if f then two else s two)) true ∧
    omegaComputedDistance (lead g false a) (lead g true b) = s (Burst a) + s (Burst b) ∧
    TreeZ.LT (defect (lead g false a) (lead g true b)) 𝟘 := by
  obtain ⟨_,hd,_,_,hn⟩ := opposite_clocks g (Burst a) (Burst b)
  exact ⟨addressed p q hk e false a,addressed p q hl f true b,hd,hn⟩

/-- This covers all mode choices, including the second component of
    either packet and distinct choices of delay. -/
theorem all_components (a b : TreeN) :
    TreeZ.LT (defect (center g false a) (center g true b)) 𝟘 :=
  (opposite_clocks g a b).2.2.2.2

end CNNA.PaperETrain
