import Action13Packets
import Action13Windows

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEPrototype
open LocalStar.Rootless.RegisterExistingComplex LocalStar.Rootless.PortBridge
open CNNA.PaperEPilot
namespace CNNA.PaperEAction
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "R" => ffFoilAdjacentCoord o
local notation "T" => omegaRealTwo
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 560000
set_option maxRecDepth 8192

open CNNA.PaperESource (Machine)
open CNNA.SixArm (Site)
open CNNA.PaperETrigger (unaltered)
open CNNA.DotActiveDetector (fraction)

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n : TreeN)

open CNNA.PaperESync (prior)
open CNNA.PaperELagCoding (cut)
open CNNA.NullScreen CNNA.PaperESpace

def between (i j : TreeN) :=
  area p (chart p (row m g K q n i)) (chart p (row m g K q n j))

def time (Λ : Lorentz) (z : R175Coordinates) (x τ : F) (i j : TreeN) :=
  let Z := stamp m g K q n Λ z x
  τ * (metric (delta z (Z j)) (Λ.run CNNA.PaperEClock.unitTime) +
       -metric (delta z (Z i)) (Λ.run CNNA.PaperEClock.unitTime))

theorem time_eq (hg : ofQ (gain n) ≤ K) {i j d : TreeN}
    (hi : event m g K q n i) (hj : event m g K q n j) (hd : j=i+d)
    (Λ : Lorentz) (z : R175Coordinates) (x τ : F) :
    time m g K q n Λ z x τ i j = τ*num d := by
  have hh := (duration m g K q n hi hj hd hg Λ z x (fun t => τ*num t)
    (fun a b => by rw [natR_add,left_distrib])).2
  rw [natR_one,mul_one] at hh
  exact hh

theorem three_events (hg : ofQ (gain n) ≤ K) (hn : L (s thirteenTicks) n) :
    event m g K q n fourTicks ∧ event m g K q n eightTicks ∧ event m g K q n thirteenTicks := by
  have ht := TreeN.lt_of_succ_le hn
  have hu := TreeN.lt_trans (show Lt eightTicks thirteenTicks from
    TreeN.lt_of_succ_le (TreeN.PathLE.succ_le _ _ (TreeN.le_add eightTicks fourTicks))) ht
  have hv := TreeN.lt_of_le_of_lt (TreeN.le_add fourTicks fourTicks) hu
  obtain ⟨a,b,c,_⟩ := gaps
  exact ⟨(event_iff m g K q n hg _).mpr ⟨hv,a⟩,(event_iff m g K q n hg _).mpr ⟨hu,b⟩,
    (event_iff m g K q n hg _).mpr ⟨ht,c⟩⟩

theorem comparison (hg : ofQ (gain n) ≤ K) (hn : L (s thirteenTicks) n)
    (Λ : Lorentz) (z : R175Coordinates) (x τ : F) :
    let a := between m g K q n
    let t := time m g K q n Λ z x τ
    a fourTicks eightTicks = h*D q ∧ a eightTicks thirteenTicks = h*D q ∧
    t fourTicks eightTicks = τ*num fourTicks ∧ t eightTicks thirteenTicks = τ*num (s fourTicks) := by
  obtain ⟨hi,hj,hk⟩ := three_events m g K q n hg hn
  obtain ⟨_,_,_,ha,hb⟩ := gaps
  exact ⟨(packet m g K q n hg hi hj ha).2.2,(packet m g K q n hg hj hk hb).2.2,
    time_eq m g K q n hg hi hj (d:=fourTicks) rfl Λ z x τ,
    time_eq m g K q n hg hj hk (d:=s fourTicks) (TreeN.add_succ _ _).symm Λ z x τ⟩

/-- A packet triangle is not a constant positive energy times the waiting
    time for the next source contact, even up to one common conversion. -/
theorem interarrival_obstruction (hg : ofQ (gain n) ≤ K) (hn : L (s thirteenTicks) n)
    (Λ : Lorentz) (z : R175Coordinates) (x τ ε α : F) (ht : 𝟘 < τ) (he : 𝟘 < ε) :
    ¬∀ i j, event m g K q n i → event m g K q n j → prior cut j = s (prior cut i) →
      ε*time m g K q n Λ z x τ i j = α*between m g K q n i j := by
  intro candidate
  obtain ⟨hi,hj,hk⟩ := three_events m g K q n hg hn
  obtain ⟨_,_,_,ha,hb⟩ := gaps
  obtain ⟨a,b,c,d⟩ := comparison m g K q n hg hn Λ z x τ
  have hf := candidate _ _ hi hj ha
  have hs := candidate _ _ hj hk hb
  rw [a,c] at hf
  rw [b,d] at hs
  have hz := TreeR.mul_left_cancel_of_apart (Or.inr ht : RApart τ 𝟘)
    (TreeR.mul_left_cancel_of_apart (Or.inr he : RApart ε 𝟘) (hf.trans hs.symm))
  have hy : num (s fourTicks) ≤ num fourTicks := by rw [← hz]; exact TreeR.le_refl _
  exact TreeN.not_lt_of_le ((TreeR.natR_le_iff _ _).2 hy) (TreeN.lt_succ_self _)

end CNNA.PaperEAction
