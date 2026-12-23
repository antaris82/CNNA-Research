import Unit15SRobust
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

open CNNA.PaperFNativeBinary
open CNNA.PaperEClock (Setup)
variable {p : N} {ρ α τ : Type} {signal : τ → τ → F}

theorem powers (r : Extension p ρ α τ signal) (t : TreeN) (x y : α) :
    r.pair (travel r.evolve x t) (travel r.evolve y t) = r.pair x y := by
  induction t with
  | nil => rfl
  | cons h t ih => exact (r.preserve _ _).trans ih

def iterated (r : Extension p ρ α τ signal) (t : TreeN) : Extension p ρ α τ signal :=
  { r with evolve := fun x => travel r.evolve x t, preserve := powers r t }

variable {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN) (a : Extension p ρ α C dot)

def observer (j : ρ) (i t : TreeN) :=
  evaluation m g ideal n (iterated a t) j i

def intensity_match (j k : ρ) :=
   D (observer m g n a j u (divider b)) = D (lateRail m g K r n b u) ∧
   D (observer m g n a k four (divider b)) = D (lateRail m g K r n b four)

theorem tolerance (j : ρ) (t : TreeN) :
    eighth*D (observer m g n a j four t) ≤ eighth + D (observer m g n a j u t) :=
  robust (iterated a t) (PaperESource.start m ideal n) (V p g) j

theorem leakage (j : ρ) (t : TreeN) (h : nine8 ≤ D (observer m g n a j four t)) :
    eighth*eighth ≤ D (observer m g n a j u t) := by
  have hp := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt eighth_pos) h)
     (tolerance m g n a j t)
  rw [show nine8 = 𝟙 + eighth from by rw [nine8,ofQ_add,ofQ_one];rfl,left_distrib,mul_one] at hp
  exact unadd hp

variable (hn : lt o n) (hK : 𝟘 ≤ K) (h4 : 𝟙 ≤ K*stimulus four)
include hn hK h4

theorem targets :
    D (lateRail m g K r n b u) = 𝟘 ∧ D (lateRail m g K r n b four) = nine8 := by
  obtain ⟨hl,hu⟩ := (equations m g K ideal n hn hK h4).2
  rw [late_at,late_at,hl,hu,(silent_row p).2,late_weight]
  change ((𝟘:F)*𝟘+𝟘*𝟘) = 𝟘 ∧ _
  rw [zero_mul,zero_add]
  exact ⟨rfl,rfl⟩

theorem rail_bound {j k : ρ} (h : intensity_match m g K r n b a j k) :
    ofQ quarterQ ≤ sq a.reservoir j k := by
  obtain ⟨hl,hu⟩ := targets m g K r n b hn hK h4
  have he := contraction (iterated a (divider b)) (PaperESource.start m ideal n) (V p g) j k
  change sq dot (observer m g n a j u (divider b)) (observer m g n a k four (divider b)) ≤
      seven8 + sq a.reservoir j k at he
  rw [dark_zero (h.1.trans hl),sq_dot,h.2,hu,← quarter_gap] at he
  exact unadd he

theorem no_independent_rail (j : ρ) : ¬ intensity_match m g K r n b a j j := by
  intro h
  have he := rail_bound m g K r n b a hn hK h4 h
  rw [sq_zero,← ofQ_zero] at he
  exact TreeR.not_lt_of_le he (ofQ_lt_ofQ quarter_pos)

end CNNA.PaperEUnit.Source
