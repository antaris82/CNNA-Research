import ServiceRun
import H11Wave
import H12Remainder
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
namespace CNNA.PaperEService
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

theorem quad_cut (x y : Quad) : eval x ≤ eval y ∨ eval y < eval x := by
    let r := qadd y (qneg x)
    have he : eval r = eval y + -eval x := by rw [eval_add,eval_neg]
    cases decideNonneg r with
    | isTrue h =>
        rw [he,CNNA.PaperECalibration.legap] at h
        exact Or.inl h
    | isFalse h =>
        have hn : eval r ≠ 𝟘 := fun e => h (e ▸ TreeR.le_refl _)
        rcases eval_apart_zero r hn with hl|hl
        · have hh := TreeR.add_lt_add_right (eval x) hl
          rw [he,add_assoc,neg_add_cancel,add_zero,zero_add] at hh
          exact Or.inr hh
        · exact False.elim (h (TreeR.le_of_lt hl))

theorem input_data (hc : Captures p c q n W z i a) :
    Window (received p c W n z i) ∧ Cut (received p c W n z i) := by
    obtain ⟨h,h'⟩ := drive_window hc
    refine ⟨⟨h,fun t => ⟨(h' t).1,TreeR.le_trans (h' t).2
        (TreeR.add_le_add_left _ (TreeR.le_of_lt ceiling_lt))⟩⟩,?_⟩
    intro t j
    rw [← received_eval hc,← nextNum]
    have hq := quad_cut (wave i n a t) (product (qconst (natCast (s j))) pricePair)
    rw [product_eval,eval_const,price_eval] at hq
    exact hq

theorem captured_total (hc : Captures p c q n W z i a) (hk : 𝟘 ≤ K)
    (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) (t : TreeN) :
    ∃ u xs, Runs p g κ K (received p c W n z i) t u xs :=
    total p g hk hg hκ (input_data hc).1 (input_data hc).2 t

theorem forced {j l : TreeN} {x r : F} (h : x = P * (num l+r))
    (hr : 𝟘 < r ∧ r < 𝟙) (h₁ : num j*P ≤ x) (h₂ : x ≤ (num j+𝟙)*P) :
    j = l := by
    rw [h] at h₁ h₂
    apply TreeN.le_antisymm
    · apply TreeN.le_of_not_lt
      intro hh
      have ha : num (s l) ≤ num j := (TreeR.natR_le_iff _ _).1 (TreeN.succ_le_of_lt hh)
      rw [nextNum] at ha
      have hb := TreeR.add_lt_add_right (num l) hr.2
      rw [add_comm r,add_comm 𝟙] at hb
      have hw := TreeR.mul_lt_mul_of_pos_left price_pos (TreeR.lt_of_lt_of_le hb ha)
      rw [mul_comm (num j)] at h₁
      exact TreeR.not_lt_of_le h₁ hw
    · apply TreeN.le_of_not_lt
      intro hh
      have ha : num (s j) ≤ num l := (TreeR.natR_le_iff _ _).1 (TreeN.succ_le_of_lt hh)
      rw [nextNum] at ha
      have hb := TreeR.add_lt_add_right (num l) hr.1
      rw [zero_add,add_comm r] at hb
      have hw := TreeR.mul_lt_mul_of_pos_left price_pos (TreeR.lt_of_le_of_lt ha hb)
      rw [mul_comm (num j+𝟙)] at h₂
      exact TreeR.not_lt_of_le h₂ hw

end CNNA.PaperEService
