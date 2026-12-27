import Phase3_0271.H12Slots
import Phase3_0271.DriveWindow
import Phase3_0271.TrackingCell

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking
namespace CNNA.PaperECompletion

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)
local notation "D" => (𝟙+𝟙:F)

variable (p : N) (g : FFLateralSite)

theorem lamp_floor (κ : F) {K : F} (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (Y : TreeN → F)
    (hy : Y o = 𝟘) (hi : ∀ t, Y (s t) ≤ Y t + P) (t : TreeN) :
    Y t ≤ mass p g (tape p g κ P K Y t) * P + P := by
    have hp := TreeR.le_of_lt price_pos
    induction t with
    | nil =>
        change Y o ≤ (𝟘:F)*P + P
        rw [hy,zero_mul,zero_add]
        exact hp
    | cons h t ih =>
        cases h
        let xs := tape p g κ P K Y t
        let m := mass p g xs
        let x := Y (s t) + -(m*P + P)
        have hm : Y (s t) ≤ (m*P + P) + P :=
            TreeR.le_trans (hi t) (TreeR.add_le_add_right P ih)
        have hx := TreeR.add_le_add_right (-(m*P+P)) hm
        rw [add_right_comm (m*P+P),add_neg_cancel,zero_add] at hx
        have hu : x ≤ yield (K*x) * P := yield_covers hk hp hg hx
        have hv := TreeR.add_le_add_right (m*P+P) hu
        unfold x at hv
        rw [add_assoc (Y (s t)),neg_add_cancel,add_zero,← add_assoc] at hv
        have hw : m*P ≤ mass p g (recoat p g κ xs) * P := by
            have hh := TreeR.mul_le_mul_of_nonneg_left hp
                (recoat_live p g κ (tape_live p g κ P K Y t)).2
            rw [mul_comm P,mul_comm P] at hh
            exact hh
        change Y (s t) ≤ (lamp p g (fresh p g P K (Y (s t)) xs) +
            mass p g (recoat p g κ xs))*P + P
        rw [PaperEActivation.fresh,fresh_lamp,right_distrib,right_distrib,one_mul]
        exact TreeR.le_trans hv (TreeR.add_le_add_right P (TreeR.add_le_add_left _ hw))

variable {p} {c : Site} {W : H p → H p} {q : C} {n a : TreeN} {z : TreeZ} {i : Bool} {K : F}

theorem arm_floor (κ : F) (hc : Captures p c q n W z i a) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) {k : TreeN} (hl : L k n) {t : TreeN}
    (ht : L (tick k+a) t) :
    acc i q k ≤ mass p g (tape p g κ P K (drive p c W (launchAt p c q n z) i) t) + 𝟙 := by
    let Y := drive p c W (launchAt p c q n z) i
    obtain ⟨hy,hi⟩ := drive_window hc
    have h₀ := lamp_floor p g κ hk hg Y hy
        (fun j => TreeR.le_trans (hi j).2 (TreeR.add_le_add_left _ hq)) t
    have h₁ : Y (tick k+a) ≤ Y t := by
        obtain ⟨d,hd⟩ := TreeN.exists_of_le ht
        rw [hd]
        clear hd
        induction d with
        | nil =>
            change Y (tick k+a) ≤ Y ((tick k+a)+o)
            rw [TreeN.add_zero]
            exact TreeR.le_refl _
        | cons i d ih =>
            cases i
            change Y (tick k+a) ≤ Y ((tick k+a)+s d)
            rw [TreeN.add_succ]
            exact TreeR.le_trans ih (hi _).1
    have h₂ : Y (tick k+a) = P * acc i q k := by
        unfold Y drive
        rw [current_bank hc,CNNA.PaperETrain.delay,settled p q hl]
        rfl
    have h₃ := TreeR.le_trans h₁ h₀
    rw [h₂,mul_comm P] at h₃
    apply TreeR.le_of_not_lt
    intro ha
    have hu := TreeR.mul_lt_mul_of_pos_left price_pos ha
    rw [mul_comm P,mul_comm P,right_distrib,one_mul] at hu
    exact TreeR.not_lt_of_le h₃ hu

theorem pair_floor (κ : F) {b : TreeN} (hA : Captures p c q n W z false a)
    (hB : Captures p c q n W z true b) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) {k : TreeN} (hl : L k n) {t : TreeN}
    (ha : L (tick k+a) t) (hb : L (tick k+b) t) :
    let xs := fun i => tape p g κ P K (drive p c W (launchAt p c q n z) i) t
    num k * capacity q ≤ (mass p g (xs false) + mass p g (xs true)) + D := by
    have h := TreeR.add_le_add (arm_floor g κ hA hq hk hg hl ha) (arm_floor g κ hB hq hk hg hl hb)
    rw [total_input,add_add_add_comm] at h
    exact h

end CNNA.PaperECompletion
