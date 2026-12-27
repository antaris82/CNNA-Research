import Phase3_0271.RegrowthLatency
import Phase3_0271.H12Latency

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion

namespace CNNA.PaperEWaiting

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion

theorem bound_eq (κ : F) (m : TreeN) :
    bound κ m = (𝟙+𝟙)*amplifier (factor κ) m := by
    induction m with
    | nil => rw [bound,amplifier,mul_one]
    | cons h n ih => rw [bound,amplifier,ih,mul_left_comm]

theorem factor_gt {κ : F} (hk : 𝟙 < κ) : 𝟙 < factor κ := by
    have h := TreeR.add_lt_add_right (𝟙:F)
        (TreeR.mul_pos twice_pos (TreeR.lt_trans TreeR.zero_lt_one hk))
    rwa [zero_add,add_comm] at h

private theorem floor_poly (x z : F) :
    x + (𝟙 + -x)*(z*((𝟙+𝟙) + -z)) =
    (x + (𝟙+𝟙)*z)*((𝟙 + -z)*(𝟙 + -z)) + (z*z)*(𝟙+((𝟙 + -z)+(𝟙 + -z))) := by
    let a := PE.var o
    let b := PE.var (s o)
    let e := PE.one
    let u := e + -b
    exact polyCheck_sound (lookup [x,z]) (show polyCheck
        (a + (e + -a)*(b*((e+e) + -b)))
        ((a + (e+e)*b)*(u*u) + (b*b)*(e+(u+u))) = true from by decide +kernel)

variable (p : N) (g : FFLateralSite)

theorem one_step {κ : F} (hk : 𝟘 ≤ κ) {v : H p} (h : Live p g v)
    (hu : lamp p g (renew p g κ v) < 𝟙) :
    (factor κ * lamp p g v) *
        (reserve (κ*lamp p g v)*reserve (κ*lamp p g v)) ≤ lamp p g (renew p g κ v) := by
    have hz := prod_nonneg hk (lamp_bounds p g h).1
    have hl := TreeR.le_trans (renew_grow p g hk h hu) (TreeR.le_of_lt hu)
    have he : response (κ * lamp p g v) = κ * lamp p g v :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ hz hl
    have hp := gap_nonneg hl
    have hp' := TreeR.add_le_add hp hp
    rw [add_zero] at hp'
    have ht := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))) hp'
    rw [add_zero] at ht
    have hq := prod_nonneg (prod_nonneg hz hz) ht
    rw [renew,contact_balance p g _ _ h,yield,reserve,he,floor_poly,factor,
        right_distrib 𝟙,one_mul,mul_assoc (𝟙+𝟙)]
    have ht := TreeR.add_le_add_left
        ((lamp p g v + (𝟙+𝟙)*(κ*lamp p g v)) *
            ((𝟙 + -(κ*lamp p g v))*(𝟙 + -(κ*lamp p g v)))) hq
    rwa [add_zero] at ht

theorem odds {κ : F} (hk : 𝟙 < κ) {v : H p} (h : Live p g v)
    (m : TreeN) (hu : lamp p g (orbit p g κ v m) < 𝟙) :
    (amplifier (factor κ) m * lamp p g v) *
        (𝟙 + -lamp p g (orbit p g κ v m)) ≤ lamp p g (orbit p g κ v m) := by
    have hκ := TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hk)
    induction m with
    | nil =>
        change (𝟙 * lamp p g v) * (𝟙 + -lamp p g v) ≤ lamp p g v
        have ha := (lamp_bounds p g h).1
        have hb := TreeR.add_le_add_right (𝟙 + -lamp p g v) ha
        rw [zero_add,add_left_comm,add_neg_cancel,add_zero] at hb
        have hc := TreeR.mul_le_mul_of_nonneg_left ha hb
        rw [mul_one] at hc
        rwa [one_mul]
    | cons i n ih =>
        cases i
        let w := orbit p g κ v n
        have hw := live_orbit p g κ h n
        have hp := ih (TreeR.lt_of_le_of_lt (renew_mono p g κ hw) hu)
        have hfac := TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one (factor_gt hk))
        have hh := TreeR.mul_le_mul_of_nonneg_left hfac hp
        have hs := slack (κ*lamp p g w)
        have ha := TreeR.mul_le_mul_of_nonneg_left (prod_nonneg hs hs) hh
        let r := reserve (κ*lamp p g w)
        change (r*r)*(factor κ *((amplifier (factor κ) n * lamp p g v) *
            (𝟙 + -lamp p g w))) ≤ (r*r)*(factor κ * lamp p g w) at ha
        rw [mul_comm (r*r),mul_comm (r*r)] at ha
        change ((factor κ*amplifier (factor κ) n)*lamp p g v) *
            (𝟙 + -lamp p g (renew p g κ w)) ≤ lamp p g (renew p g κ w)
        rw [renew_gap p g κ hw,← mul_assoc,← mul_assoc]
        rw [← mul_assoc,← mul_assoc,← mul_assoc (factor κ)] at ha
        exact TreeR.le_trans ha (one_step p g hκ hw hu)

private theorem cap {κ x a : F} (hk : 𝟘 ≤ κ) (ha : 𝟘 ≤ a) (hg : κ*x < 𝟙)
    (ho : a*(𝟙 + -x) ≤ x) : (κ + -𝟙) * a < 𝟙 := by
    have hu := TreeR.add_le_add_left (κ + -𝟙) (gap_nonneg (TreeR.le_of_lt hg))
    rw [add_zero,add_assoc,← add_assoc (-𝟙:F),neg_add_cancel,zero_add] at hu
    have he : κ*(𝟙 + -x) = κ + -(κ*x) := by rw [left_distrib,mul_one,mul_neg]
    rw [← he] at hu
    have hl := TreeR.mul_le_mul_of_nonneg_left ha hu
    rw [mul_comm a (κ + -𝟙),mul_left_comm a κ] at hl
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans hl
        (TreeR.mul_le_mul_of_nonneg_left hk ho)) hg

theorem cost {κ : F} (hk : 𝟙 < κ) {v : H p} (h : Live p g v)
    (m : TreeN) (hu : lamp p g (orbit p g κ v m) < 𝟙) :
    (κ + -𝟙) * (amplifier (factor κ) m * lamp p g v) < factor κ := by
    have hκ := TreeR.lt_trans TreeR.zero_lt_one hk
    have hb := TreeR.add_lt_add_right (-𝟙) hk
    rw [add_neg_cancel] at hb
    cases m with
    | nil =>
        have hc := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) (lamp_bounds p g h).2
        rw [mul_one] at hc
        have ha := TreeR.add_lt_add_right (𝟙+𝟙:F) hκ
        rw [zero_add,add_comm κ] at ha
        have hd := TreeR.add_lt_add_right (κ + -𝟙) (TreeR.lt_trans twice_pos ha)
        rw [zero_add] at hd
        have he : (𝟙+𝟙+κ)+(κ + -𝟙) = factor κ := by
            rw [factor,right_distrib,one_mul,add_assoc (𝟙+𝟙),add_left_comm κ κ,
                ← add_assoc κ κ,add_comm (κ+κ) (-𝟙),← add_assoc (𝟙+𝟙),
                add_assoc 𝟙 𝟙,add_neg_cancel,add_zero]
        rw [he] at hd
        rw [amplifier,one_mul]
        exact TreeR.lt_of_le_of_lt hc hd
    | cons i n =>
        cases i
        have hw := live_orbit p g κ h n
        have hl := TreeR.lt_of_le_of_lt (renew_mono p g κ hw) hu
        have hg := TreeR.lt_of_le_of_lt (renew_grow p g (TreeR.le_of_lt hκ) hw hu) hu
        have ha := prod_nonneg (TreeR.le_of_lt (amplifier_pos (factor_gt hk) n))
            (lamp_bounds p g h).1
        have ht := cap (TreeR.le_of_lt hκ) ha hg (odds p g hk h n hl)
        have hf := TreeR.lt_trans TreeR.zero_lt_one (factor_gt hk)
        have hr := TreeR.mul_lt_mul_of_pos_left hf ht
        rw [mul_one,mul_left_comm (factor κ) (κ + -𝟙),← mul_assoc (factor κ)] at hr
        exact hr

theorem window {κ G v : F} (hk : 𝟙 < κ) (hg : 𝟙 ≤ G)
    (hv : 𝟘 ≤ v) (hu : v ≤ 𝟙) (m : TreeN) :
    (bound κ m * (G*v) < 𝟙 →
      lamp p g (orbit p g κ (start_cell p g (G*v)) m) < 𝟙) ∧
    (lamp p g (orbit p g κ (start_cell p g (G*v)) m) < 𝟙 →
      (κ + -𝟙) * (amplifier (factor κ) m * v) < factor κ) := by
    have hG := TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg
    have hκ := TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hk)
    refine ⟨fun h => TreeR.lt_of_le_of_lt
        (fresh_upper p g hκ (prod_nonneg hG hv) m) h, ?_⟩
    intro ht
    have hi : Live p g (start_cell p g (G*v)) :=
        live_contact p g _ _ (ready_live p g)
    have hl : v ≤ lamp p g (start_cell p g (G*v)) := by
        have hp := TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
        have hy := yield_covers hG hp (by rwa [mul_one]) hu
        rw [start_cell,lamp_fresh,one_mul]
        rwa [mul_one] at hy
    have hb := TreeR.add_lt_add_right (-𝟙) hk
    rw [add_neg_cancel] at hb
    have hx := TreeR.mul_le_mul_of_nonneg_left
        (TreeR.le_of_lt (amplifier_pos (factor_gt hk) m)) hl
    exact TreeR.lt_of_le_of_lt (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) hx)
        (cost p g hk hi m ht)

end CNNA.PaperEWaiting
