import NoGlobalGain
import ActiveBlocks
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
open CNNA.PaperECalibration
local notation "D" => c109Half

open CNNA.PaperETemporal.Substep

private theorem early_late (i : Bool) (k : TreeN) :
    acc i ideal k ≤ earlyInput ideal i k ∧ earlyInput ideal i k ≤ acc i ideal (s k) := by
  have hp : 𝟘 ≤ ofQ earlyQ := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.le_of_lt splitQ_pos.1)
  have hh : ofQ earlyQ ≤ 𝟙 := by
    rw [← ofQ_one]
    exact ofQ_le_ofQ (TOField.le_of_lt early_upper)
  have hw : 𝟘 ≤ deposit i (turn ideal k) := by
    rw [calibrated_deposit]
    exact (feed_bound apparatus.out i k).1
  have ha := TreeR.add_le_add_left (acc i ideal k) (r84C_mul_nonneg hp hw)
  have hb := TreeR.mul_le_mul_of_nonneg_left hw hh
  rw [mul_one,mul_comm] at hb
  rw [add_zero] at ha
  exact ⟨ha,TreeR.add_le_add_left _ hb⟩

/-- Only the requests for actual releases on the reference path are tested.
    No margin is imposed on the dark branch. -/
def FireMargin (K : F) :=
  ∀ i k, (early i k = u → 𝟙 ≤ K*(price * balance ideal i true k)) ∧
         (late i k = u → 𝟙 ≤ K*(price * balance ideal i false k))

private theorem carry_forward {K : F} (hk : 𝟘 ≤ K) {x y : F} (hm : x ≤ y)
    (h : 𝟙 ≤ K*(price*x)) : 𝟙 ≤ K*(price*y) :=
  TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left hk
    (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) hm))

theorem no_saturation (K : F) (hk : 𝟘 ≤ K) : ¬ FireMargin K := by
  intro h
  apply no_tail_margin K hk o
  intro k hlow i
  clear hlow
  induction k with
  | nil =>
    intro h0
    change TreeN.PathLT o (book i false o).1 at h0
    change 𝟙 ≤ K*(price * balance ideal i false o)
    rcases lb i o with hl|hl
    · have h₁ := late_eq i o
      rw [hl,TreeN.add_zero] at h₁
      apply carry_forward hk _ ((h i o).1 _)
      · unfold balance
        rw [h₁]
        exact TreeR.add_le_add_right _ (early_late i o).2
      · rw [h₁] at h0
        change TreeN.PathLT o (o+early i o) at h0
        rw [TreeN.zero_add] at h0
        exact (eb i o).resolve_left (Ne.symm (TreeN.ne_of_lt h0))
    · exact (h i o).2 hl
  | cons r k ih =>
    cases r
    intro h0
    change TreeN.PathLT o (book i false (s k)).1 at h0
    change 𝟙 ≤ K*(price * balance ideal i false (s k))
    rcases lb i (s k) with hl|hl
    · have h₁ := late_eq i (s k)
      rw [hl,TreeN.add_zero] at h₁
      apply carry_forward hk (x := balance ideal i true (s k))
      · unfold balance

        rw [h₁]
        exact TreeR.add_le_add_right _ (early_late i (s k)).2
      · rcases eb i (s k) with he|he
        · have hb : (book i true (s k)).1 = (book i false k).1 := by
            change tally i (s k) + early i (s k) = tally i (s k)
            rw [he,TreeN.add_zero]
          rw [h₁,hb] at h0
          apply carry_forward hk _ (ih h0)
          unfold balance
          rw [hb]
          exact TreeR.add_le_add_right _ (early_late i (s k)).1
        · exact (h i (s k)).1 he
    · exact (h i (s k)).2 hl

end CNNA.PaperEActivation
