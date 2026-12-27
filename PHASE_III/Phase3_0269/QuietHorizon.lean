import Phase3_0269.QuietDecisionLogic
import Phase3_0269.FixedLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.RealProtectedDecision CNNA.QuietTerminal CNNA.QuietDecisionLogic
open CNNA.JointStep (rotor rotor_unit plus minus)
namespace CNNA.QuietHorizon

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "R" => nativeOutletSurvival
local notation "P" => r240Powers

theorem radius_margin (m : F) (hm : 𝟘 < m) (h : m*m < 𝟙) : 𝟘 < 𝟙 + -m := by
    have hu := TreeR.add_lt_add_right (-(m*m)) h
    rw [add_neg_cancel] at hu
    apply c109_pos_of_mul_pos (c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) hm)
    have he : (𝟙+ -m)*(𝟙+m) = 𝟙 + -(m*m) := by
        let X := PE.var o
        exact polyCheck_sound (lookup [m]) (show polyCheck
            ((PE.one+ -X)*(PE.one+X)) (PE.one+ -(X*X)) = true from by decide +kernel)
    rwa [he]

theorem survival_bounds (b n : TreeN) :
        𝟘 < cl104Pow (R b) n ∧ cl104Pow (R b) n ≤ 𝟙 := by
    obtain ⟨hl,hu⟩ := native_outlet_survival_interval b
    induction n with
    | nil => exact ⟨TreeR.zero_lt_one,TreeR.le_refl _⟩
    | cons d n ih =>
        cases d
        have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hl) ih.2
        rw [mul_one] at h
        exact ⟨TreeR.mul_pos hl ih.1,TreeR.le_trans h (TreeR.le_of_lt hu)⟩

theorem small_witness (m k : F) (hm : 𝟘 < m) (hd : m*m < 𝟙)
        (hk : 𝟘 < k) (hk1 : k ≤ 𝟙) :
        ∃ y : F, 𝟘 < y ∧ y*y ≤ m*m ∧ y + k*m ≤ k := by
    have h := radius_margin m hm hd
    have hs : k*(𝟙+ -m) ≤ 𝟙 := by
        have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt h) hk1
        rw [mul_one,mul_comm _ k] at hh
        have hn := TreeR.add_le_add_right (-m) (TreeR.le_of_lt hm)
        rw [zero_add,add_neg_cancel] at hn
        have hr := TreeR.add_le_add_left (𝟙 : F) hn
        rw [add_zero] at hr
        exact TreeR.le_trans hh hr
    let y := m*(k*(𝟙+ -m))
    have hy : 𝟘 < y := TreeR.mul_pos hm (TreeR.mul_pos hk h)
    have ha := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hm) hs
    rw [mul_one] at ha
    refine ⟨y,hy,c109_sq_le_sq (TreeR.le_of_lt hy) ha,?_⟩
    have h1 := c109_le_one_of_sq (TreeR.le_of_lt hm) (TreeR.le_of_lt hd)
    have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos hk h)) h1
    rw [mul_one,mul_comm _ m] at hb
    have hc := TreeR.add_le_add_right (k*m) hb
    have ht : k*(𝟙+ -m)+k*m=k := by rw [left_distrib,mul_one,mul_neg,add_assoc,neg_add_cancel,add_zero]
    rw [ht] at hc
    exact hc

private theorem finite_split (x v u : C) (k : F) :
        (M (csq x) (M v (csub U (M (creal k) (csq u))))).2 =
            gap x v + -(k*gap (M x u) v) := by
    let z := M (csq x) v
    have ht : M z (M (creal k) (csq u)) = M (creal k) (M (csq (M x u)) v) := by
        have he : csq (M x u) = M (csq x) (csq u) := c106_mul_four x u x u
        rw [he,← r173Rotation_mul_assoc,r173Rotation_mul_comm z,r173Rotation_mul_assoc]
        unfold z
        rw [r173Rotation_mul_assoc,r173Rotation_mul_comm v (csq u),← r173Rotation_mul_assoc (csq x) (csq u) v]
    rw [← r173Rotation_mul_assoc]
    change (M z (cadd U (cneg (M (creal k) (csq u))))).2 = _
    rw [cmul_add,cmul_neg,r173Rotation_mul_one,ht,creal_scale]
    rfl

variable (p : N) (c : CNNA.SixArm.Site) (b : TreeN)

theorem score_difference_tail (x v : C) (hx : G x) (hv : MomentSpec (R b) (rotor b) v) (n : TreeN) :
        (accounts p c b x hx).left n + -(accounts p c b x hx).right n =
        gap x v + -(cl104Pow (R b) n * gap (M x (P (rotor b) n)) v) := by
    obtain ⟨hl,hr⟩ := CNNA.SixArm.snapshot p c b _ (rotor_unit b) x hx n
    change CNNA.SixArm.score p c b (rotor b) plus _ n + -CNNA.SixArm.score p c b (rotor b) minus _ n = _
    obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
    rw [hl,hr]
    have he : leftSum b x (rotor b) n + -rightSum b x (rotor b) n =
            (M (csq x) (outletFiniteMoment (R b) (rotor b) n)).2 := FixedLimit.register_difference b n x
    rw [he,
        outlet_finite_moment_closed _ _ _ _ (TreeR.le_of_lt h0) h1 (rotor_unit b) hv,
        power_mul,power_real,csq,csq,power_mul (rotor b)]
    exact finite_split _ _ _ _

private theorem no_lock {l r k y t m : F} (hk : 𝟘 ≤ k) (hy : 𝟘 < y)
        (hb : y+k*m ≤ k) (hs : l + -r = y + -(k*t)) (hu : t ≤ m) (hd : -t ≤ m) :
        ¬ Locked l r k := by
    intro h
    rcases h with hl | hr
    · have hh := TreeR.add_lt_add_right (-r) hl
      rw [add_comm r k,add_assoc,add_neg_cancel,add_zero,hs,← mul_neg] at hh
      exact TreeR.not_lt_of_le (TreeR.le_trans
        (TreeR.add_le_add_left y (TreeR.mul_le_mul_of_nonneg_left hk hd)) hb) hh
    · have hh := TreeR.add_lt_add_right (-l) hr
      have he : r+ -l = -(l + -r) := by rw [neg_add,neg_neg,add_comm]
      rw [add_comm l k,add_assoc,add_neg_cancel,add_zero,he,hs,neg_add,neg_neg] at hh
      have ha := TreeR.add_le_add_right (-y) (TreeR.le_of_lt hy)
      rw [add_neg_cancel,zero_add] at ha
      exact TreeR.not_lt_of_le (TreeR.le_trans (TreeR.add_le_add
        (TreeR.le_trans ha (TreeR.le_of_lt hy)) (TreeR.mul_le_mul_of_nonneg_left hk hu)) hb) hh

theorem unbounded_firing_time (n : TreeN) :
        ∃ x : C, ∃ hx : G x, Fires p c b x ∧
        ∀ j : TreeN, TreeN.PathLE j n →
        ¬ Locked ((accounts p c b x hx).left j) ((accounts p c b x hx).right j)
            ((accounts p c b x hx).rest j) := by
    obtain ⟨v,hv⟩ := moment_exists_native b
    obtain ⟨m,hm,hs,_⟩ := max_gap_attained b v hv
    have hd := MomentGap.rotor_moment_strict b v hv
    rw [← hs] at hd
    obtain ⟨hk,hk1⟩ := survival_bounds b n
    obtain ⟨y,hy,hb,hy'⟩ := small_witness m _ hm hd hk hk1
    rw [hs] at hb
    obtain ⟨x,hx,he⟩ := (gap_image_iff b v hv y).mpr hb
    refine ⟨x,hx,(fires_iff_gap p c b x v hx hv).mpr (Or.inr (by rwa [he])),?_⟩
    intro j hj hj'
    let a := accounts p c b x hx
    obtain ⟨hl,hr⟩ := a.accounts_monotone hj
    have hh := persistent_lock (a.balance j) (a.balance n) hl hr hj'
    have hgt := gap_bound _ v (r173Rotation_mul_unit _ _ hx (power_unit _ (rotor_unit b) n))
    rw [← hs] at hgt
    obtain ⟨hu,hn⟩ := r67C_abs_le_of_sq_le _ m (TreeR.le_of_lt hm) hgt
    have ht := score_difference_tail p c b x v hx hv n
    rw [he] at ht
    exact no_lock (TreeR.le_of_lt hk) hy hy' ht hu hn hh

end CNNA.QuietHorizon
