import EulerLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.SurvivalCalibration
local notation "F" => TreeR QStar
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "T" => CNNA.EarlyInlet.scaledTime
local notation "K" => (ofQ sixteenQ : F)

theorem exp_le_one (x u : F) (hx : 𝟘≤x) (hu : ExpNeg x u) : u≤𝟙 := by
    have h := TreeR.le_trans (c109_mul_nonneg (TreeR.le_of_lt (exp_pos x u hx hu)) hx) (exp_bound x u hx hu)
    have h' := TreeR.add_le_add_right u h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h'

theorem exp_lower (x u : F) (hx : 𝟘≤x) (hu : ExpNeg x u) : 𝟙 + -u≤x := by
    have hx2 := TreeR.add_le_add hx hx
    rw [zero_add] at hx2
    have h := (estimate x u hx hu 𝟘 x TreeN.zero (TreeR.le_refl _) (TreeR.le_of_lt TreeR.zero_lt_one) hx
      (by rw [mul_zero]; exact hx2) (by rw [mul_zero,zero_add]; exact TreeR.le_refl _)).1
    change (𝟙:F)≤u+x at h
    have h' := TreeR.add_le_add_right (-u) h
    rwa [add_right_comm,add_neg_cancel,zero_add] at h'

theorem exp_difference_bounds (x y u v : F) (hx : 𝟘≤x) (hxy : x≤y)
    (hu : ExpNeg x u) (hv : ExpNeg y v) :
    v*(y+ -x) ≤ u+ -v ∧ u+ -v ≤ y+ -x := by
    let d := y+ -x
    have hd : 𝟘≤d := c109_sub_nonneg_of_le hxy
    obtain ⟨w,hw⟩ := exp_exists d hd
    have he : x+d=y := by
      unfold d
      rw [← add_assoc,add_right_comm,add_neg_cancel,zero_add]
    have hh := exp_add x d u w hx hd hu hw
    rw [he] at hh
    have hprod : u*w=v := exp_unique hh hv
    have hun : 𝟘≤u := TreeR.le_of_lt (exp_pos x u hx hu)
    have huo : u≤𝟙 := exp_le_one x u hx hu
    have hlo := TreeR.mul_le_mul_of_nonneg_left hun (exp_bound d w hd hw)
    rw [← mul_assoc,hprod,left_distrib u,mul_one,mul_neg,hprod] at hlo
    have hhi := TreeR.mul_le_mul_of_nonneg_left hun (exp_lower d w hd hw)
    rw [left_distrib u,mul_one,mul_neg,hprod] at hhi
    have hhi' := TreeR.mul_le_mul_of_nonneg_left hd huo
    rw [mul_comm d u,mul_one] at hhi'
    exact ⟨hlo,TreeR.le_trans hhi hhi'⟩

theorem exp_antitone (x y u v : F) (hx : 𝟘≤x) (hxy : x≤y)
    (hu : ExpNeg x u) (hv : ExpNeg y v) : v≤u := by
    have hd := exp_difference_bounds x y u v hx hxy hu hv
    have h0 := TreeR.le_trans
      (c109_mul_nonneg (TreeR.le_of_lt (exp_pos y v (TreeR.le_trans hx hxy) hv)) (c109_sub_nonneg_of_le hxy)) hd.1
    have h := TreeR.add_le_add_right v h0
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

theorem exp_strict (x y u v : F) (hx : 𝟘≤x) (hxy : x<y)
    (hu : ExpNeg x u) (hv : ExpNeg y v) : v<u := by
    have hd := exp_difference_bounds x y u v hx (TreeR.le_of_lt hxy) hu hv
    have h0 := TreeR.add_lt_add_right (-x) hxy
    rw [add_neg_cancel] at h0
    have hp := TreeR.mul_pos (exp_pos y v (TreeR.le_trans hx (TreeR.le_of_lt hxy)) hv) h0
    have h := TreeR.add_lt_add_right v (TreeR.lt_of_lt_of_le hp hd.1)
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

theorem exp_order_iff (x y u v : F) (hx : 𝟘≤x) (hy : 𝟘≤y)
    (hu : ExpNeg x u) (hv : ExpNeg y v) : x≤y ↔ v≤u := by
    constructor
    · intro h
      exact exp_antitone x y u v hx h hu hv
    · intro h
      apply TreeR.le_of_not_lt
      intro h'
      exact TreeR.not_lt_of_le h (exp_strict y x v u hy h' hv hu)

theorem exp_strict_iff (x y u v : F) (hx : 𝟘≤x) (hy : 𝟘≤y)
    (hu : ExpNeg x u) (hv : ExpNeg y v) : x<y ↔ v<u := by
    constructor
    · intro h
      exact exp_strict x y u v hx h hu hv
    · intro h
      have hxy := (exp_order_iff x y u v hx hy hu hv).mpr (TreeR.le_of_lt h)
      have hd := (exp_difference_bounds x y u v hx hxy hu hv).2
      have hp := TreeR.add_lt_add_right (-v) h
      rw [add_neg_cancel] at hp
      have h0 := TreeR.add_lt_add_right x (TreeR.lt_of_lt_of_le hp hd)
      rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h0

theorem exp_injective (x y u : F) (hx : 𝟘≤x) (hy : 𝟘≤y)
    (hu : ExpNeg x u) (hv : ExpNeg y u) : x=y :=
    TreeR.le_antisymm ((exp_order_iff x y u u hx hy hu hv).mpr (TreeR.le_refl _))
      ((exp_order_iff y x u u hy hx hv hu).mpr (TreeR.le_refl _))

theorem actual_survival_exponent (n : TreeN → TreeN) (τ u : F)
    (ht : ConvergesTo (fun b => T b (n b)) τ)
    (hs : ConvergesTo (fun b => P (R b) (n b)) u) :
    𝟘≤τ ∧ ExpNeg (K*τ) u ∧ 𝟘<u ∧ u≤𝟙 := by
    have hτ := limit_nn ht (fun b => CNNA.EarlyInlet.time_nonneg b (n b))
    have hn := c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτ
    obtain ⟨v,hv⟩ := exp_exists _ hn
    have hEq := TreeR.limit_unique (scaled_survival n τ v ht hv) hs
    rw [hEq] at hv
    exact ⟨hτ,hv,exp_pos _ _ hn hv,exp_le_one _ _ hn hv⟩

theorem survival_time_order (n m : TreeN → TreeN) (τ σ u v : F)
    (ht : ConvergesTo (fun b => T b (n b)) τ)
    (hs : ConvergesTo (fun b => T b (m b)) σ)
    (hu : ConvergesTo (fun b => P (R b) (n b)) u)
    (hv : ConvergesTo (fun b => P (R b) (m b)) v) :
    (τ≤σ ↔ v≤u) ∧ (τ<σ ↔ v<u) := by
    obtain ⟨hτ,hexτ,_,_⟩ := actual_survival_exponent n τ u ht hu
    obtain ⟨hσ,hexσ,_,_⟩ := actual_survival_exponent m σ v hs hv
    have hpτ := c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτ
    have hpσ := c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hσ
    have h0 := exp_order_iff _ _ _ _ hpτ hpσ hexτ hexσ
    have h1 := exp_strict_iff _ _ _ _ hpτ hpσ hexτ hexσ
    constructor
    · constructor
      · intro h
        exact h0.mp (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt sixteen_pos) h)
      · intro h
        apply TreeR.le_of_not_lt
        intro h'
        exact TreeR.not_lt_of_le (h0.mpr h) (TreeR.mul_lt_mul_of_pos_left sixteen_pos h')
    · constructor
      · intro h
        exact h1.mp (TreeR.mul_lt_mul_of_pos_left sixteen_pos h)
      · intro h
        have h' := h1.mpr h
        obtain ⟨j,hj⟩ := TreeR.exists_inv_of_apart (Or.inr sixteen_pos : RApart K 𝟘)
        have hj' : j*K=𝟙 := by rwa [mul_comm]
        have hpos : 𝟘<j := c109_pos_of_mul_pos sixteen_pos (by rw [hj']; exact TreeR.zero_lt_one)
        have hr := TreeR.mul_lt_mul_of_pos_left hpos h'
        rwa [← mul_assoc,hj',one_mul,← mul_assoc,hj',one_mul] at hr

theorem survival_time_injective (n m : TreeN → TreeN) (τ σ u : F)
    (ht : ConvergesTo (fun b => T b (n b)) τ)
    (hs : ConvergesTo (fun b => T b (m b)) σ)
    (hu : ConvergesTo (fun b => P (R b) (n b)) u)
    (hv : ConvergesTo (fun b => P (R b) (m b)) u) : τ=σ := by
    obtain ⟨hτ,hexτ,_,_⟩ := actual_survival_exponent n τ u ht hu
    obtain ⟨hσ,hexσ,_,_⟩ := actual_survival_exponent m σ u hs hv
    exact TreeR.mul_left_cancel_of_apart (Or.inr sixteen_pos : RApart K 𝟘)
      (exp_injective _ _ _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτ)
        (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hσ) hexτ hexσ)

theorem survival_lag_bounds (n m : TreeN → TreeN) (τ σ u v : F)
    (ht : ConvergesTo (fun b => T b (n b)) τ)
    (hs : ConvergesTo (fun b => T b (m b)) σ)
    (hu : ConvergesTo (fun b => P (R b) (n b)) u)
    (hv : ConvergesTo (fun b => P (R b) (m b)) v)
    (h : τ≤σ) :
    v*(K*(σ+ -τ))≤u+ -v ∧ u+ -v≤K*(σ+ -τ) := by
    obtain ⟨hτ,hexτ,_,_⟩ := actual_survival_exponent n τ u ht hu
    obtain ⟨hσ,hexσ,_,_⟩ := actual_survival_exponent m σ v hs hv
    have hh := exp_difference_bounds _ _ _ _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) hτ)
      (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt sixteen_pos) h) hexτ hexσ
    rw [← mul_neg,← left_distrib] at hh
    exact hh

end CNNA.SurvivalCalibration
