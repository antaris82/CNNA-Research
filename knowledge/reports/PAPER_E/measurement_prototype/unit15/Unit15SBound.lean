import Unit15SOrbit
import Unit15SMetric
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
variable (q : C) (n b : TreeN) {ρ α : Type}

theorem ideal_sq : D ideal = (𝟙:F)+𝟙 := by
  change (𝟙:F)*𝟙 + (-𝟙)*(-𝟙) = _
  rw [one_mul,neg_mul,mul_neg,neg_neg,one_mul]

def evaluation {τ : Type} {signal : τ → τ → F} (r : Extension p ρ α τ signal)
    (j : ρ) (i : TreeN) := result r (PaperESource.start m q n) (V p g) (pilot p i) j

def reproduces (r : Extension p ρ α C dot) (i j : ρ) :=
    evaluation m g q n r i u = pairOut m g K (loaded m g q n u) ∧
    evaluation m g q n r j four = pairOut m g K (loaded m g q n four)

variable (hn : lt o n) (hK : 𝟘 ≤ K) (h4 : 𝟙 ≤ K*stimulus four)
include hn hK h4

theorem packet_bound (r : Extension p ρ α C dot) {i j : ρ}
    (h : reproduces m g K q n r i j) :
    D q ≤ seven8 + sq r.reservoir i j := by
  have hc := contraction r (PaperESource.start m q n) (V p g) i j
  change sq dot (evaluation m g q n r i u) (evaluation m g q n r j four) ≤ _ at hc
  obtain ⟨hl,hu⟩ := (equations m g K q n hn hK h4).2
  rwa [h.1,h.2,hl,hu,sq_dot] at hc

theorem minimum (r : Extension p ρ α C dot) {i j : ρ}
    (h : reproduces m g K ideal n r i j) :
    nine8 ≤ sq r.reservoir i j := by
  have he := packet_bound m g K ideal n hn hK h4 r h
  rw [ideal_sq,← deficit] at he
  exact unadd he

theorem independent_impossible (r : Extension p ρ α C dot) (i : ρ) :
    ¬ reproduces m g K ideal n r i i := by
  intro h
  have he := minimum m g K n hn hK h4 r h
  rw [sq_zero] at he
  exact TreeR.not_lt_of_le he excess

omit hn hK h4 in
theorem ready_sq (p : N) (g : FFLateralSite) :
    sq (B p) (V p g) (R p g u) = ((𝟙:F)+𝟙)+(𝟙+𝟙) := by
  have he := contact_pair p g 𝟙 𝟙 (V p g) (V p g)
  rw [contact_fire p g 𝟙 𝟙 (by rw [one_mul]; exact TreeR.le_refl _),ready_norm] at he
  change B p (R p g u) (R p g u) = (𝟙:F)+𝟙 at he
  rw [sq,omegaHaarCompletion_pair_comm _ (R p g u) (V p g),ready_record,ready_norm,he,
      neg_zero,add_zero,zero_add,neg_neg]

def signals (i : TreeN) :=
  (newest m g K (loaded m g q n i),pairOut m g K (loaded m g q n i))

theorem combined_minimum (r : Extension p ρ α (H p × C) combined) {i j : ρ}
    (hl : evaluation m g ideal n r i u = signals m g K ideal n u)
    (hu : evaluation m g ideal n r j four = signals m g K ideal n four) :
    nine8 + ((𝟙+𝟙)+(𝟙+𝟙)) ≤ sq r.reservoir i j := by
  have hh := contraction r (PaperESource.start m ideal n) (V p g) i j
  change sq combined (evaluation m g ideal n r i u) (evaluation m g ideal n r j four) ≤ _ at hh
  obtain ⟨⟨a,b⟩,d,e⟩ := equations m g K ideal n hn hK h4
  rw [hl,hu,signals,signals,a,b,d,e] at hh
  have he : sq combined (V p g,ZC) (R p g u,ideal) =
      sq (B p) (V p g) (R p g u) + sq dot ZC ideal :=
    split_sq (fun x y : H p × C => B p x.1 y.1) (fun x y => dot x.2 y.2) (V p g,ZC) (R p g u,ideal)
  rw [he,ready_sq,sq_dot,ideal_sq,add_comm] at hh
  have hx : (𝟙:F)+𝟙 + ((𝟙+𝟙)+(𝟙+𝟙)) = seven8 + (nine8 + ((𝟙+𝟙)+(𝟙+𝟙))) := by
    rw [← add_assoc seven8 nine8,deficit]
  rw [hx] at hh
  exact unadd hh

end CNNA.PaperEUnit.Source
