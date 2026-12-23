import PadHold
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

/-- A positive delay retains the previous orbit certificate. Zero also admits
    a fresh contact already stored by the unchanged receiver dynamics. -/
def FastRelease (κ K y : F) (xs : List (H p)) (d : TreeN) : Prop :=
    Release p g κ K y xs d ∨ (d = o ∧ 𝟙 ≤ K*(y + -((mass p g xs+𝟙)*P)))

variable {κ K y : F} {j r : TreeN} {xs zs : List (H p)}

theorem same_fast_release (hm : mass p g xs = mass p g zs)
    (hr : FastRelease p g κ K y xs r) : FastRelease p g κ K y zs r := by
    rcases hr with h|⟨he,h⟩
    · exact Or.inl (same_release p g hm h)
    · exact Or.inr ⟨he,by rw [← hm]; exact h⟩

/-- Saturation at the first contact is exact, including equality. -/
theorem stored_fresh_iff :
    Stored p g (fresh p g P K y xs) ↔ 𝟙 ≤ K*(y + -((mass p g xs+𝟙)*P)) := by
    constructor
    · intro hs
      have hv : Live p g (fresh p g P K y xs) := live_contact p g _ _ (ready_live p g)
      have e := stored_lamp p g hs hv.2
      rw [fresh,fresh_lamp] at e
      apply TreeR.le_of_not_lt
      intro hlt
      have he : yield (K*(y + -((mass p g xs+𝟙)*P))) < 𝟙 :=
          CNNA.DotActiveDetector.fraction_strict hlt
      rw [e] at he
      exact TreeR.lt_irrefl _ he
    · intro h
      exact contact_span p g _ _ (ready_live p g).1 (fun _ => Or.inr h)

theorem zero_release_iff (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hu : y ≤ (mass p g xs+𝟙)*P + P) :
    FastRelease p g κ K y xs o ↔
      fresh p g P K y xs = ffDRPPhaseReady p g ∨ Stored p g (fresh p g P K y xs) := by
    rw [no_start_iff p g hk hg hu,stored_fresh_iff]
    constructor
    · intro h
      rcases h with hc|⟨_,hs⟩
      · exact Or.inl hc
      · exact Or.inr hs
    · intro h
      rcases h with hc|hs
      · exact Or.inl hc
      · exact Or.inr ⟨rfl,hs⟩

theorem fast_transaction (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (h : Rest p g xs j) (hu : y ≤ (num j+𝟙)*P + P)
    {d : TreeN} (hr : FastRelease p g κ K y xs d) :
    (y ≤ (num j+𝟙)*P ∧ Rest p g (serve p g κ K y xs d) j) ∨
    (¬ y ≤ (num j+𝟙)*P) ∧ Rest p g (serve p g κ K y xs d) (s j) := by
    rcases hr with hrel|⟨rfl,hfull⟩
    · exact transaction p g hk hg h hu hrel
    · have hv : Live p g (fresh p g P K y xs) := live_contact p g _ _ (ready_live p g)
      have hs : Stored p g (fresh p g P K y xs) := (stored_fresh_iff p g).mpr hfull
      refine Or.inr ⟨?_,.hot (rest_shift p g κ h) hv hs⟩
      intro hle
      rw [← (exact_mass p g h).1] at hle
      have he := stored_lamp p g hs hv.2
      rw [passive p g hk hle,lamp_ready] at he
      exact TreeR.lt_irrefl _ (he ▸ (TreeR.zero_lt_one (K := QStar)) : (𝟙:F) < 𝟙)

private theorem rest_head {v : H p} (h : Rest p g (v :: xs) j) :
    v = ffDRPPhaseReady p g ∨ Stored p g v := by
    cases h with
    | cold _ => exact Or.inl rfl
    | hot _ _ hs => exact Or.inr hs

/-- Starting from a settled tape, zero extra ticks are admissible exactly
    when the receiver is again settled immediately after the contact. -/
theorem immediate_iff (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (h : Rest p g xs j) (hu : y ≤ (num j+𝟙)*P + P) :
    FastRelease p g κ K y xs o ↔ ∃ k, Rest p g (serve p g κ K y xs o) k := by
    constructor
    · intro hr
      rcases fast_transaction p g hk hg h hu hr with ⟨_,hj⟩|⟨_,hj⟩
      · exact ⟨j,hj⟩
      · exact ⟨s j,hj⟩
    · rintro ⟨k,hr⟩
      rw [← (exact_mass p g h).1] at hu
      apply (zero_release_iff p g hk hg hu).mpr
      change Rest p g (fresh p g P K y xs :: recoat p g κ xs) k at hr
      exact rest_head p g hr

end CNNA.PaperEPadding
