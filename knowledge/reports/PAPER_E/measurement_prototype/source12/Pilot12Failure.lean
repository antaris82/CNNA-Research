import Pilot12Receiver
import DotUnitGain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperEPilot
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
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

open CNNA.DotActiveDetector (lamp_fresh fraction fraction_strict)

theorem weight (q : C) {n k : TreeN} (ht : lt k n) :
    readout g (system m g K q n (s k)).1 = fraction (K*stimulus k) := by
  rw [independent m g K q (TreeN.succ_le_of_lt ht)]
  have he := memory g (blade p) (bias p) K p (startPort p) (h:=n) (t:=k) (a:=o)
    (by rw [TreeN.add_zero]; exact TreeN.succ_le_of_lt ht)
  rw [CNNA.PaperETrigger.sample,TreeN.add_zero] at he
  rw [readout,supply,he]
  change lamp p g (contact p g K (bias p (pilot p k)) (V p g)) = _
  rw [lamp_fresh]
  change fraction (K*bias p (pilot p k)) = _
  rw [law]; rfl

theorem sharp (q : C) (n : TreeN) (hp : 𝟘 ≤ K) :
    ofQ (gain n) ≤ K ↔ ∀ k, lt k n → (fresh g (system m g K q n (s k)) ↔ cut k = true) := by
  refine ⟨fun h _ ht => iff_cut m g K q n h ht,fun h => ?_⟩
  apply (gain_iff n K).mpr
  refine ⟨hp,fun k ht => ⟨fun hc => ?_,fun hd => ?_⟩⟩
  · have hh := (h k ht).mpr hc
    rw [fresh,weight m g K q ht] at hh
    apply TreeR.le_of_not_lt
    intro he
    have hu := fraction_strict he
    rw [hh] at hu
    exact TreeR.lt_irrefl _ hu
  · have hh := TreeR.mul_le_mul_of_nonneg_left hp (nonpositive hd)
    rwa [mul_zero] at hh

theorem missed_record (q : C) (hp : 𝟘 ≤ K) (j : TreeN) :
    ∃ k, L j k ∧ cut k = true ∧ ∀ n, lt k n →
      readout g (system m g K q n (s k)).1 < 𝟙 := by
  obtain ⟨k,ht,hb,_,hc⟩ := missed_after K hp j
  refine ⟨k,ht,hb,fun n hn => ?_⟩
  rw [weight m g K q hn]
  exact fraction_strict hc

theorem lower_cost (x : H p) : B p x (step m x) ≤ B p x x := by
  have hn := omegaHaarCompletion_energy_nonneg p (omegaHaarCompletion_difference p x (step m x))
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    step_pair,omegaHaarCompletion_pair_comm _ (step m x) x] at hn
  apply TreeR.le_of_not_lt
  intro h
  have a := TreeR.add_lt_add_right (-(B p x (step m x))) h
  rw [add_neg_cancel] at a
  have b := TreeR.add_lt_add_right (-(B p x x)) h
  rw [add_neg_cancel] at b
  have he := TreeR.add_lt_add_right (-(B p x (step m x)+ -(B p x x))) a
  rw [zero_add] at he
  apply TreeR.not_lt_of_le hn
  exact TreeR.lt_trans he (by
    have hh := TreeR.add_lt_add_right (-(B p x (step m x)+ -(B p x x))) b
    rwa [zero_add,add_neg_cancel] at hh)

def clicked (p : N) (g : FFLateralSite) (K : F) (w : H p) :=
  contact p g K (bias p w) (V p g)

theorem pairing_loss (x w v : H p) (h₀ : K*bias p w ≤ 𝟘) (h₁ : 𝟙 ≤ K*bias p v) :
    let a := clicked p g K w
    let b := clicked p g K v
    B p (blade p w) (blade p v) + B p a b + B p (switch m x (lamp p g a)) (switch m x (lamp p g b))
      < B p w v + B p (V p g) (V p g) + B p x x := by
  dsimp only [clicked]
  rw [blade,omegaHaarCompletion_responseStep_pair,contact_ready p g K _ h₀,
      contact_fire p g K _ h₁,lamp_ready,lamp_record,empty,full,ready_record,ready_norm,add_zero]
  have h := TreeR.add_lt_add_right (B p w v)
    (CNNA.Elastic.sum_pos (TreeR.zero_lt_one (K:=QStar)) TreeR.zero_lt_one)
  rw [zero_add,add_comm _ (B p w v)] at h
  exact TreeR.lt_of_le_of_lt (TreeR.add_le_add (TreeR.le_refl _) (lower_cost m x))
    (TreeR.add_lt_add_right _ h)

end CNNA.PaperEPilot
