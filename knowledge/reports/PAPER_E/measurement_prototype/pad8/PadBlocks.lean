import PadMachine
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
open CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "Ready" => ffDRPPhaseReady
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
variable {p} {c : Site} {W : H p → H p} {z : TreeZ} {n a b k t u : TreeN} {i : Bool} {κ K : F}
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "loc" => CNNA.PaperESpace.port
local notation "w" => CNNA.PaperESpace.stream
variable {T R : H p → H p} {d : TreeN → TreeN} {f : TreeN → C} {J : TreeN}

def gaps (D : TreeN) : TreeN → TreeN
    | [] => o
    | [_] => o
    | [_,_] => D
    | [_,_,_] => D
    | _::_::_::_::t => gaps D t

theorem pattern (D k : TreeN) :
    gaps D (tick k) = o ∧ gaps D (s (tick k)) = o ∧
    gaps D (s (s (tick k))) = D ∧ gaps D (s (s (s (tick k)))) = D := by
    induction k with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons h k ih => cases h; exact ih

theorem two_gaps (p : N) (n D : TreeN) : Prep (w p q n) (gaps D) (tick n) D := by
    intro t ht
    obtain ⟨k,hk⟩ := CNNA.DotActiveDetector.four_cases t
    have hu : L (tick k) t := by
        rcases hk with h|h|h|h
        · rw [h]; exact TreeN.le_refl _
        · rw [h]; exact TreeN.le_succ _
        · rw [h]; exact TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)
        · rw [h]; exact TreeN.le_trans (TreeN.le_succ _)
            (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))
    have hl : L (s k) n := by
        rcases TreeN.le_or_lt n k with h|h
        · exact False.elim (TreeN.not_lt_of_le (TreeN.le_trans
             (CNNA.DotActiveDetector.tick_mono h) hu) (TreeN.lt_of_succ_le ht))
        · exact TreeN.succ_le_of_lt h
    have ha := contacts p q hl false o
    have hb := contacts p q hl true o
    dsimp only at ha hb
    simp only [TreeN.add_zero] at ha hb
    rcases hk with h|h|h|h
    · left; rw [h,CNNA.PaperESpace.stream,ha.1,hb.1]
    · left; rw [h,CNNA.PaperESpace.stream,ha.2.1,hb.2.1]
    · right; rw [h,(pattern D k).2.2.1]; exact TreeN.le_refl _
    · right; rw [h,(pattern D k).2.2.2]; exact TreeN.le_refl _

theorem cadence (D k : TreeN) : clock (gaps D) (tick (s k)) =
    s (s (s (s (clock (gaps D) (tick k))))) + (D+D) := by
    obtain ⟨h0,h1,h2,h3⟩ := pattern D k
    change s (s (s (s (clock (gaps D) (tick k)) + gaps D (tick k))
         + gaps D (s (tick k))) + gaps D (s (s (tick k)))) + gaps D (s (s (s (tick k)))) = _
    rw [h0,h1,h2,h3,TreeN.add_zero,TreeN.add_zero,← TreeN.succ_add,TreeN.add_assoc]

theorem finite_blocks (hh : Native p c U U T R) (z : TreeZ) (a b n : TreeN)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) :
    ∃ D, ∀ E, L D E → ∀ k, L (s k) n → ∀ i e r,
        let xs := used p c g T z a b n κ K (gaps E) i k e r
        Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧
        FullSlots p g xs (book i e k).1 := by
    obtain ⟨D,hD⟩ := actual g hh z a b n hk hg hκ
    refine ⟨D,?_⟩
    intro E hE
    exact hD (gaps E) (fun t ht =>
        (two_gaps p n E t ht).imp_right (TreeN.le_trans hE))

end CNNA.PaperEPadding
