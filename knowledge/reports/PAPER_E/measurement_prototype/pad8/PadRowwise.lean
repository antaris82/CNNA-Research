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
local notation "L" => TreeN.PathLE
local notation "LT" => TreeN.PathLT
variable (p : N) (g : FFLateralSite)

/-- The reference schedule has a release witness at each supplied row. -/
def RowRelease (κ K : F) (Y : TreeN → F) (r : TreeN → TreeN) (n : TreeN) : Prop :=
    ∀ t, LT t n → Release p g κ K (Y (s t)) (sample p g κ K Y r t) (r t)

def RowDominates (r d : TreeN → TreeN) (n : TreeN) : Prop := ∀ t, LT t n → L (r t) (d t)

variable {κ K : F} {Y : TreeN → F} {r d : TreeN → TreeN}

theorem rowwise (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y) (n : TreeN)
    (hr : RowRelease p g κ K Y r n) (hd : RowDominates r d n) :
    ∃ j, num j*P ≤ Y n ∧ Y n ≤ (num j+𝟙)*P ∧
        Rest p g (sample p g κ K Y r n) j ∧ Rest p g (sample p g κ K Y d n) j := by
    induction n with
    | nil =>
        refine ⟨o,?_,?_,.empty,.empty⟩
        · change num o*P ≤ Y o
          rw [hw.1,show num o = 𝟘 from rfl,zero_mul]; exact TreeR.le_refl _
        · change Y o ≤ (num o+𝟙)*P
          rw [hw.1,show num o = 𝟘 from rfl,zero_add,one_mul]; exact TreeR.le_of_lt price_pos
    | cons c t ih =>
        cases c
        have prevR : RowRelease p g κ K Y r t := fun k h => hr k (TreeN.lt_trans h (TreeN.lt_succ_self t))
        have prevD : RowDominates r d t := fun k h => hd k (TreeN.lt_trans h (TreeN.lt_succ_self t))
        obtain ⟨j,hlo,hhi,hR,hD⟩ := ih prevR prevD
        have hcap := TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hhi)
        have hrel := hr t (TreeN.lt_succ_self t)
        have hrelD := same_release p g ((exact_mass p g hR).1.trans (exact_mass p g hD).1.symm) hrel
        have hgap := hd t (TreeN.lt_succ_self t)
        rcases transaction p g hk hg hR hcap hrel with ⟨hcold,hstate⟩|⟨hhot,hstate⟩
        · rcases transaction p g hk hg hD hcap hrelD with ⟨_,hstateD⟩|⟨hnot,_⟩
          · exact ⟨j,TreeR.le_trans hlo (hw.2 t).1,hcold,hstate,more p g hk hstateD hcold hgap⟩
          · exact False.elim (hnot hcold)
        · rcases transaction p g hk hg hD hcap hrelD with ⟨hbad,_⟩|⟨_,hstateD⟩
          · exact False.elim (hhot hbad)
          · have hlo' : num (s j)*P ≤ Y (s t) := by
                rw [nextNum]
                exact TreeR.le_of_not_lt (fun hf => hhot (TreeR.le_of_lt hf))
            have hhi' : Y (s t) ≤ (num (s j)+𝟙)*P := by
                rw [nextNum,right_distrib (num j+𝟙),one_mul]
                exact hcap
            exact ⟨s j,hlo',hhi',hstate,more p g hk hstateD hhi' hgap⟩

theorem rowwise_mass (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y) (n : TreeN)
    (hr : RowRelease p g κ K Y r n) (hd : RowDominates r d n) :
    mass p g (sample p g κ K Y d n) = mass p g (sample p g κ K Y r n) := by
    obtain ⟨j,_,_,hR,hD⟩ := rowwise p g hk hg hw n hr hd
    exact (exact_mass p g hD).1.trans (exact_mass p g hR).1.symm

end CNNA.PaperEPadding
