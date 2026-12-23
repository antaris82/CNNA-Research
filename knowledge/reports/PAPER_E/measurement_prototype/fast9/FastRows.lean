import FastOptimal
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
local notation "LT" => TreeN.PathLT
variable (p : N) (g : FFLateralSite)

def testRow (κ K y : F) (j : TreeN) : TreeN → Prop
    | [] => y ≤ (num j+𝟙)*P ∨ 𝟙 ≤ K*(y + -((num j+𝟙)*P))
    | _::d => y ≤ (num j+𝟙)*P ∨ 𝟙 ≤ κ * lamp p g (orbit p g κ
        (contact p g K (y + -((num j+𝟙)*P)) (ffDRPPhaseReady p g)) d)

def rowTests (κ K : F) (Y : TreeN → F) (d : TreeN → TreeN) (n : TreeN) : Prop :=
    ∀ t, LT t n → ∀ j, num j*P ≤ Y t → Y t ≤ (num j+𝟙)*P →
        testRow p g κ K (Y (s t)) j (d t)

variable {κ K : F} {Y : TreeN → F} {d : TreeN → TreeN}

theorem tested_release {xs : List (OmegaHaarNamedEnergyCompletion p)} {j r : TreeN} {y : F}
    (hm : mass p g xs = num j) :
    testRow p g κ K y j r ↔ y ≤ (num j+𝟙)*P ∨ FastRelease p g κ K y xs r := by
    cases r with
    | nil =>
        rw [testRow,FastRelease,Release,hm]
        constructor
        · exact fun h => h.imp_right (fun hs => Or.inr ⟨rfl,hs⟩)
        · rintro (hc|hc|⟨_,hs⟩)
          · exact Or.inl hc
          · exact Or.inl hc
          · exact Or.inr hs
    | cons b r =>
        rw [testRow,FastRelease,Release,fresh,hm]
        constructor
        · exact fun h => h.imp_right Or.inl
        · rintro (hc|hs|⟨he,_⟩)
          · exact Or.inl hc
          · exact Or.inr hs
          · cases he

theorem hot_test_iff {xs : List (OmegaHaarNamedEnergyCompletion p)} {j : TreeN} {y : F}
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 ≤ κ)
    (h : Rest p g xs j) (hu : y ≤ (num j+𝟙)*P + P)
    (hh : (num j+𝟙)*P < y) (r : TreeN) :
    testRow p g κ K y j r ↔ ∃ k, Rest p g (serve p g κ K y xs r) k := by
    rw [tested_release p g (exact_mass p g h).1,fast_optimal p g hk hg hκ h hu hh]
    exact ⟨fun hq => hq.resolve_left (fun hc => TreeR.not_lt_of_le hc hh),Or.inr⟩

theorem fast_rows (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y) (n : TreeN)
    (ht : rowTests p g κ K Y d n) :
    ∃ j, num j*P ≤ Y n ∧ Y n ≤ (num j+𝟙)*P ∧ Rest p g (sample p g κ K Y d n) j := by
    induction n with
    | nil =>
        refine ⟨o,?_,?_,.empty⟩
        · change num o*P ≤ Y o
          rw [hw.1,show num o = 𝟘 from rfl,zero_mul]
          exact TreeR.le_refl _
        · change Y o ≤ (num o+𝟙)*P
          rw [hw.1,show num o = 𝟘 from rfl,zero_add,one_mul]
          exact TreeR.le_of_lt price_pos
    | cons c t ih =>
        cases c
        obtain ⟨j,hlo,hhi,hs⟩ := ih (fun k h => ht k (TreeN.lt_trans h (TreeN.lt_succ_self t)))
        have hcap := TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hhi)
        rcases (tested_release p g (exact_mass p g hs).1).mp (ht t (TreeN.lt_succ_self t) j hlo hhi) with hc|hrel
        · refine ⟨j,TreeR.le_trans hlo (hw.2 t).1,hc,?_⟩
          apply stable p g hk _ hc
          rw [tickAt,passive p g hk (by rw [(exact_mass p g hs).1]; exact hc)]
          exact .cold (rest_shift p g κ hs)
        rcases fast_transaction p g hk hg hs hcap hrel with ⟨hc,hs'⟩|⟨hh,hs'⟩
        · exact ⟨j,TreeR.le_trans hlo (hw.2 t).1,hc,hs'⟩
        · refine ⟨s j,?_,?_,hs'⟩
          · rw [nextNum]
            exact TreeR.le_of_not_lt (fun hf => hh (TreeR.le_of_lt hf))
          · rw [nextNum,right_distrib (num j+𝟙),one_mul]
            exact hcap

end CNNA.PaperEPadding
