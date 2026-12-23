import FastAdmission
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)
variable {κ K y : F} {j r : TreeN} {xs : List (H p)} {v : H p}

/-- On the initial contact, saturation gives the actual first record vector. -/
theorem first_record_iff :
    fresh p g P K y xs = ffDRPPhaseRecord p g (s o) ↔
      𝟙 ≤ K*(y + -((mass p g xs+𝟙)*P)) := by
    constructor
    · intro he
      apply (stored_fresh_iff p g).mp
      rw [he]
      exact .old o
    · exact contact_fire p g _ _

/-- A positive delay is tested on the last pre-renewal lamp.
    With κ ≥ 1 no already stored input is lost by this test. -/
theorem stored_renew_iff (hκ : 𝟙 ≤ κ) (hv : Live p g v) :
    Stored p g (renew p g κ v) ↔ 𝟙 ≤ κ * lamp p g v := by
    refine ⟨fun hs => TreeR.le_of_not_lt (fun hf => ?_), fun h => (saturated p g hv h).1⟩
    have hl := TreeR.mul_le_mul_of_nonneg_left (lamp_bounds p g hv).1 hκ
    rw [mul_one,mul_comm] at hl
    have h₀ := gap_pos (TreeR.lt_of_le_of_lt hl hf)
    have h₁ : 𝟘 < CNNA.DotActiveDetector.reserve (κ * lamp p g v) :=
        gap_pos (CNNA.DotActiveDetector.clamp_strict hf)
    have hz := TreeR.mul_pos h₀ (TreeR.mul_pos h₁ h₁)
    have he := stored_lamp p g hs ((renew_cost p g κ v).trans hv.2)
    rw [← renew_gap p g κ hv,he,add_neg_cancel] at hz
    exact TreeR.lt_irrefl _ hz

private theorem from_open (h : OpenCell p g v j xs) (hl : 𝟘 < lamp p g v)
    (hr : Rest p g xs r) : Stored p g v := by
    induction h generalizing r with
    | front _ =>
        cases hr with
        | cold _ =>
            rw [lamp_ready] at hl
            exact False.elim (TreeR.lt_irrefl _ hl)
        | hot _ _ hs => exact hs
    | later _ ih =>
        cases hr with
        | cold ht => exact ih ht
        | hot ht _ _ => exact ih ht

private theorem positive_orbit (κ : F) (hv : Live p g v) (hl : 𝟘 < lamp p g v)
    (d : TreeN) : 𝟘 < lamp p g (orbit p g κ v d) := by
    induction d with
    | nil => exact hl
    | cons b d ih =>
        cases b
        exact TreeR.lt_of_lt_of_le ih (renew_mono p g κ (live_orbit p g κ hv d))

/-- For an active contact every delay, including zero, is characterized by
    settlement of the whole receiver tape after exactly that many silent ticks. -/
theorem fast_optimal (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 ≤ κ)
    (h : Rest p g xs j) (hu : y ≤ (num j+𝟙)*P + P)
    (hh : (num j+𝟙)*P < y) (d : TreeN) :
    FastRelease p g κ K y xs d ↔ ∃ k, Rest p g (serve p g κ K y xs d) k := by
    constructor
    · intro hr
      rcases fast_transaction p g hk hg h hu hr with ⟨hc,_⟩|⟨_,hj⟩
      · exact False.elim (TreeR.not_lt_of_le hc hh)
      · exact ⟨s j,hj⟩
    · rintro ⟨k,hr⟩
      cases d with
      | nil => exact (immediate_iff p g hk hg h hu).mpr ⟨k,hr⟩
      | cons b d =>
          cases b
          let w := fresh p g P K y xs
          have hm := (exact_mass p g h).1
          rw [← hm] at hu hh
          have hv : Live p g w := live_contact p g _ _ (ready_live p g)
          have hw : OpenCell p g w j (tickAt p g κ K y xs) := .front (rest_shift p g κ h)
          have hy : y ≤ (mass p g (tickAt p g κ K y xs)+𝟙)*P := by
              rw [open_mass p g hw,← hm]
              exact paid p g hk hg hu
          have hop := (during p g (κ := κ) hk hw hv hy (s d)).1
          have hp := positive_orbit p g κ hv (starts p g hk hg hu hh) (s d)
          have hs := from_open p g hop hp hr
          exact Or.inl ((stored_renew_iff p g hκ (live_orbit p g κ hv d)).mp hs)

end CNNA.PaperEPadding
