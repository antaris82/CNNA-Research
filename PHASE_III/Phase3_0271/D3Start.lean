import Phase3_0271.D3Window
import Phase3_0271.ServiceHold

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion
open CNNA.PaperEActivation CNNA.PaperEService

namespace CNNA.PaperEWaiting

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price

private theorem dec {a b : F} (h : a ≤ b) : 𝟙 + -b ≤ 𝟙 + -a :=
    TreeR.add_le_add_left _ (TreeR.neg_le_neg h)

private theorem inc {a b : F} (h : 𝟙 + -b ≤ 𝟙 + -a) : a ≤ b := by
    have hu := TreeR.add_le_add_left (-𝟙:F) h
    rw [← add_assoc,← add_assoc,neg_add_cancel,zero_add,zero_add] at hu
    have hh := TreeR.neg_le_neg hu
    rwa [neg_neg,neg_neg] at hh

private theorem clamp_inc {a b : F} (ha : 𝟘 ≤ a) (h : a ≤ b) :
    response a ≤ response b := by
    apply TreeR.le_of_not_lt
    intro ht
    have hb : b ≤ 𝟙 := by
        apply TreeR.le_of_not_lt
        intro hl
        rw [response_one (TreeR.le_of_lt hl)] at ht
        exact TreeR.not_lt_of_le (response_hi a) ht
    have ea : response a = a := r84C_clampR_fixed 𝟙 TOField.zero_le_one a ha (TreeR.le_trans h hb)
    have eb : response b = b := r84C_clampR_fixed 𝟙 TOField.zero_le_one b (TreeR.le_trans ha h) hb
    rw [ea,eb] at ht
    exact TreeR.not_lt_of_le h ht

private theorem prod_inc {a b c d : F} (ha : 𝟘 ≤ a) (hc : 𝟘 ≤ c) (hab : a ≤ b)
    (hcd : c ≤ d) : a*c ≤ b*d := by
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hc hab
    rw [mul_comm c a,mul_comm c b] at h₁
    exact TreeR.le_trans h₁ (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans ha hab) hcd)

private theorem drop {a b : F} (ha : 𝟘 ≤ a) (h : a ≤ b) :
    reserve b * reserve b ≤ reserve a * reserve a :=
    prod_inc (slack b) (slack b) (dec (clamp_inc ha h)) (dec (clamp_inc ha h))

private theorem leftover (a : F) : 𝟙 + -fraction a = reserve a * reserve a := by
    rw [← fraction_complement a,add_right_comm,add_neg_cancel,zero_add]

variable (p : N) (g : FFLateralSite)

theorem lamp_order {κ : F} (hk : 𝟘 ≤ κ) {v w : H p}
    (hv : Live p g v) (hw : Live p g w) (h : lamp p g v ≤ lamp p g w) (m : TreeN) :
    lamp p g (orbit p g κ v m) ≤ lamp p g (orbit p g κ w m) := by
    induction m with
    | nil => exact h
    | cons i n ih =>
        cases i
        have ha := live_orbit p g κ hv n
        have hb := live_orbit p g κ hw n
        have hh := TreeR.mul_le_mul_of_nonneg_left hk ih
        have hl := drop (prod_nonneg hk (lamp_bounds p g ha).1) hh
        have hs := slack (κ*lamp p g (orbit p g κ w n))
        apply inc
        rw [orbit,orbit,renew_gap p g κ hb,renew_gap p g κ ha]
        exact prod_inc (gap_nonneg (lamp_bounds p g hb).2) (prod_nonneg hs hs) (dec ih) hl

theorem excess_order {κ G a b : F} (hk : 𝟘 ≤ κ) (hg : 𝟘 ≤ G)
    (ha : 𝟘 ≤ a) (hab : a ≤ b) (m : TreeN) :
    lamp p g (orbit p g κ (start_cell p g (G*a)) m) ≤
    lamp p g (orbit p g κ (start_cell p g (G*b)) m) := by
    apply lamp_order p g hk
    · exact live_contact p g _ _ (ready_live p g)
    · exact live_contact p g _ _ (ready_live p g)
    · rw [start_cell,start_cell,lamp_fresh,lamp_fresh,one_mul,one_mul]
      change fraction (G*a) ≤ fraction (G*b)
      apply inc
      rw [leftover,leftover]
      exact drop (prod_nonneg hg ha) (TreeR.mul_le_mul_of_nonneg_left hg hab)

theorem full_iff {κ : F} (hk : 𝟙 ≤ κ) {v : H p} (h : Live p g v) :
    lamp p g (renew p g κ v) = 𝟙 ↔ 𝟙 ≤ κ * lamp p g v := by
    refine ⟨?_,fun hg => (saturated p g h hg).2⟩
    intro he
    apply TreeR.le_of_not_lt
    intro hu
    have hv := (lamp_bounds p g h).1
    have hx := TreeR.mul_le_mul_of_nonneg_left hv hk
    rw [mul_one,mul_comm] at hx
    have hd := gap_pos (TreeR.lt_of_le_of_lt hx hu)
    have hκ := TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hk
    have eq : response (κ * lamp p g v) = κ * lamp p g v :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (prod_nonneg hκ hv) (TreeR.le_of_lt hu)
    have hf := renew_gap p g κ h
    rw [he,add_neg_cancel,reserve,eq] at hf
    have tp := TreeR.mul_pos hd (TreeR.mul_pos (gap_pos hu) (gap_pos hu))
    rw [← hf] at tp
    exact TreeR.lt_irrefl _ tp

theorem fresh_form (K v : F) (xs : List (H p)) :
    fresh p g P K ((mass p g xs+𝟙)*P + P*v) xs = start_cell p g ((K*P)*v) := by
    rw [fresh,add_right_comm,add_neg_cancel,zero_add,start_cell,contact,contact,gate,gate,
        one_mul,mul_assoc K]

theorem release_iff {κ : F} (hk : 𝟙 ≤ κ) (K v : F) (xs : List (H p)) (n : TreeN) :
    Release p g κ K ((mass p g xs+𝟙)*P + P*v) xs (s n) ↔
      lamp p g (orbit p g κ (start_cell p g ((K*P)*v)) (s n)) = 𝟙 := by
    have hi : Live p g (start_cell p g ((K*P)*v)) := live_contact p g _ _ (ready_live p g)
    change (𝟙 ≤ κ * lamp p g (orbit p g κ (fresh p g P K ((mass p g xs+𝟙)*P + P*v) xs) n)) ↔ _
    rw [fresh_form]
    exact (full_iff p g hk (live_orbit p g κ hi n)).symm

theorem service_window {κ K v : F} (hk : 𝟙 < κ) (hg : 𝟙 ≤ K*P) (hv : 𝟘 < v)
    (hu : v ≤ 𝟙) (xs : List (H p)) (n : TreeN) :
    let m := s n
    let y := (mass p g xs+𝟙)*P + P*v
    (bound κ m * ((K*P)*v) < 𝟙 → ¬ Release p g κ K y xs m) ∧
    (factor κ ≤ (κ + -𝟙) * (amplifier (factor κ) m * v) → Release p g κ K y xs m) := by
    have ha := window p g hk hg (TreeR.le_of_lt hv) hu (s n)
    have he := release_iff p g (TreeR.le_of_lt hk) K v xs n
    constructor
    · intro hlo hr
      have hh := ha.1 hlo
      rw [he.mp hr] at hh
      exact TreeR.lt_irrefl _ hh
    · intro hhi
      apply he.mpr
      have hi : Live p g (start_cell p g ((K*P)*v)) := live_contact p g _ _ (ready_live p g)
      apply TreeR.le_antisymm (lamp_bounds p g (live_orbit p g κ hi (s n))).2
      apply TreeR.le_of_not_lt
      intro hx
      exact TreeR.not_lt_of_le hhi (ha.2 hx)

end CNNA.PaperEWaiting
