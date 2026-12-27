import Phase3_0212.C109Main
import Phase3_0269.OmegaTransfer
import Phase3_0269.MomentGap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.JointStep
namespace CNNA.QuietTerminal

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "R" => nativeOutletSurvival

def factor (b : TreeN) : F := 𝟙 + ((R b + R b) + R b)
def gap (x v : C) : F := (M (csq x) v).2

theorem pos_of_pos_square (x : F) (hn : 𝟘 ≤ x) (h : 𝟘 < x*x) : 𝟘 < x := by
    have hu := c109_pos_add hn TreeR.zero_lt_one
    apply c109_pos_of_mul_pos hu
    rw [left_distrib,mul_one,add_comm]
    exact c109_pos_add hn h

theorem positive_inverse (x : F) (h : 𝟘 < x) : ∃ t : F, 𝟘 < t ∧ t*x = 𝟙 := by
    obtain ⟨t,ht⟩ := TreeR.exists_inv_of_apart (Or.inr h)
    rw [mul_comm] at ht
    exact ⟨t,c109_pos_of_mul_pos h (by rw [ht]; exact TreeR.zero_lt_one),ht⟩

theorem normalize (z : C) (h : 𝟘 < D z) :
        ∃ k : F, 𝟘 < k ∧ (k*k)*D z = 𝟙 ∧ G (M (creal k) z) := by
    obtain ⟨i,hi,he⟩ := positive_inverse _ h
    let k := r84C_sqrtR i
    have hk : k*k = i := r84C_sqrtR_square _ (TreeR.le_of_lt hi)
    have hp : 𝟘 < k := pos_of_pos_square k (r84C_sqrtR_nonneg _) (by rwa [hk])
    refine ⟨k,hp,by rw [hk,he],?_⟩
    change D (M (creal k) z) = 𝟙
    rw [r173Rotation_norm_mul]
    have hn : D (creal k) = k*k := c106_scalar_norm _
    rw [hn,hk,he]

private theorem half_identity (z : C) (hu : G z) :
        let w : C := (𝟙 + z.1,z.2)
        csq w = M (creal (D w)) z := by
    intro w
    rw [creal_scale]
    have hs : z.1*z.1+z.2*z.2 = 𝟙 := hu
    let X := PE.var o
    let Y := PE.var (s o)
    let T := PE.one + X
    let W := T*T + Y*Y
    let E := PE.one + -(X*X+Y*Y)
    apply Prod.ext
    · have h : (csq w).1 = D w * z.1 + (𝟙 + -(z.1*z.1 + z.2*z.2)) * (𝟙 + z.1) :=
        polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
            (T*T + -(Y*Y)) (W*X + E*T) = true from by decide +kernel)
      rw [hs,add_neg_cancel,zero_mul,add_zero] at h
      exact h
    · have h : (csq w).2 = D w * z.2 + (𝟙 + -(z.1*z.1 + z.2*z.2)) * z.2 :=
        polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
            (Y*T+T*Y) (W*Y + E*Y) = true from by decide +kernel)
      rw [hs,add_neg_cancel,zero_mul,add_zero] at h
      exact h

theorem unit_half_angle (z : C) (hu : G z) (hz : 𝟘 ≤ z.1) :
        ∃ q : C, G q ∧ csq q = z := by
    let w : C := (𝟙 + z.1,z.2)
    have h1 : 𝟘 < w.1 := by
        change 𝟘 < 𝟙 + z.1
        rw [add_comm]
        exact c109_pos_add hz TreeR.zero_lt_one
    have hw : 𝟘 < D w := by
        rw [r173RotationNorm,add_comm]
        exact c109_pos_add (c109_mul_self_nonneg _) (TreeR.mul_pos h1 h1)
    obtain ⟨k,_,he,hk⟩ := normalize w hw
    refine ⟨_,hk,?_⟩
    have hh : M w w = M (creal (D w)) z := half_identity z hu
    rw [csq,c106_mul_four,← creal_mul,hh,← r173Rotation_mul_assoc,← creal_mul,he]
    rw [r173Rotation_mul_comm]
    exact r173Rotation_mul_one z

theorem emission_pos (b : TreeN) : 𝟘 < 𝟙+ -R b := by
    have hp := TreeR.add_lt_add_right (-R b) (native_outlet_survival_interval b).2
    rwa [add_neg_cancel] at hp

theorem factor_pos (b : TreeN) : 𝟘 < factor b := by
    have h := TreeR.le_of_lt (native_outlet_survival_interval b).1
    rw [factor,add_comm]
    exact c109_pos_add (c109_add_nonneg (c109_add_nonneg h h) h) TreeR.zero_lt_one

theorem moment_exists_native (b : TreeN) :
        ∃ v, MomentSpec (R b) (rotor b) v :=
    moment_exists _ _ (TreeR.le_of_lt (native_outlet_survival_interval b).1)
        (native_outlet_survival_interval b).2 (rotor_unit b)

theorem denominator_re_pos (b : TreeN) : 𝟘 < (momentDenominator (R b) (rotor b)).1 := by
    rw [momentDenominator,creal_scale]
    change 𝟘 < 𝟙 + -(R b*(csq (rotor b)).1)
    have hq := (unit_coord_bounds (csq (rotor b))
        (r173Rotation_mul_unit _ _ (rotor_unit b) (rotor_unit b))).1
    obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt h0) hq
    rw [mul_one] at hh
    have ht := TreeR.add_lt_add_right (-(R b*(csq (rotor b)).1)) (TreeR.lt_of_le_of_lt hh h1)
    rwa [add_neg_cancel] at ht

theorem align (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        ∃ q : C, G q ∧ ∃ m : F, 𝟘 < m ∧ M (csq q) v = creal m ∧ m*m = D v := by
    let d := momentDenominator (R b) (rotor b)
    obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
    obtain ⟨k,hk,_,hu⟩ := normalize d (denominator_lower _ _ (TreeR.le_of_lt h0) h1 (rotor_unit b)).2
    have hn : 𝟘 ≤ (M (creal k) d).1 := by
        rw [creal_scale]
        exact TreeR.le_of_lt (TreeR.mul_pos hk (denominator_re_pos b))
    obtain ⟨q,hq,hq'⟩ := unit_half_angle _ hu hn
    let m := k*(𝟙 + -R b)
    have ha : M (csq q) v = creal m := by
        change M d v = creal (𝟙 + -R b) at hv
        rw [hq',r173Rotation_mul_assoc,hv,← creal_mul]
    refine ⟨q,hq,m,TreeR.mul_pos hk (emission_pos b),ha,?_⟩
    have hs : D (csq q) = 𝟙 := r173Rotation_mul_unit _ _ hq hq
    have ht := congrArg r173RotationNorm ha
    rw [r173Rotation_norm_mul,hs,one_mul] at ht
    exact (c106_scalar_norm m).symm.trans ht.symm

theorem gap_bound (x v : C) (hx : G x) : gap x v * gap x v ≤ D v := by
    let y := M (csq x) v
    have hu : D (csq x) = 𝟙 := r173Rotation_mul_unit _ _ hx hx
    have h := TreeR.add_le_add_right (y.2*y.2) (c109_mul_self_nonneg y.1)
    rw [zero_add] at h
    change y.2*y.2 ≤ D y at h
    unfold y at h
    rw [r173Rotation_norm_mul,hu,one_mul] at h
    exact h

theorem upper_semicircle (m y : F) (hm : 𝟘 < m) (hy : y*y ≤ m*m) :
        ∃ x : C, G x ∧ (M (csq x) (creal m)).2 = y := by
    let t := m*m + -(y*y)
    let w : C := (r84C_sqrtR t,y)
    have hw : D w = m*m := by
        change r84C_sqrtR t*r84C_sqrtR t + y*y = _
        rw [r84C_sqrtR_square _ (c109_sub_nonneg_of_le hy)]
        rw [add_assoc,neg_add_cancel,add_zero]
    obtain ⟨i,hi,he⟩ := positive_inverse _ hm
    have hu : G (M (creal i) w) := by
        change D (M (creal i) w) = 𝟙
        have hn : D (creal i) = i*i := c106_scalar_norm _
        rw [r173Rotation_norm_mul,hn,hw,mul_mul_mul_comm i i m m,he,one_mul]
    have hn : 𝟘 ≤ (M (creal i) w).1 := by
        rw [creal_scale]
        exact c109_mul_nonneg (TreeR.le_of_lt hi) (r84C_sqrtR_nonneg _)
    obtain ⟨x,hx,hx'⟩ := unit_half_angle _ hu hn
    refine ⟨x,hx,?_⟩
    rw [hx',r173Rotation_mul_assoc,r173Rotation_mul_comm w,← r173Rotation_mul_assoc,← creal_mul,he,
        r173Rotation_mul_comm]
    have h1 : M w (creal 𝟙) = w := r173Rotation_mul_one w
    rw [h1]

theorem gap_image_iff (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) (y : F) :
        (∃ x : C, G x ∧ gap x v = y) ↔ y*y ≤ D v := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact gap_bound x v hx
    · intro hy
      obtain ⟨q,hq,m,hm,ha,hs⟩ := align b v hv
      rw [← hs] at hy
      obtain ⟨x,hx,he⟩ := upper_semicircle m y hm hy
      refine ⟨M x q,r173Rotation_mul_unit _ _ hx hq,?_⟩
      have hh : csq (M x q) = M (csq x) (csq q) := c106_mul_four x q x q
      rw [gap,hh,r173Rotation_mul_assoc,ha]
      exact he

theorem gap_image_scaled (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) (y : F) :
        (∃ x : C, G x ∧ gap x v = y) ↔ factor b*(y*y) ≤ 𝟙 + -R b := by
    rw [gap_image_iff b v hv,MomentGap.rotor_moment b v hv]
    change y*y ≤ D v ↔ factor b*(y*y) ≤ D v*factor b
    rw [mul_comm (D v)]
    constructor
    · exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (factor_pos b))
    · intro h
      obtain ⟨i,hi,he⟩ := positive_inverse _ (factor_pos b)
      have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hi) h
      rwa [← mul_assoc i (factor b) (y*y),← mul_assoc i (factor b) (D v),he,one_mul,one_mul] at hh

theorem max_gap_attained (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        ∃ m : F, 𝟘 < m ∧ m*m = D v ∧
        (∃ x : C, G x ∧ gap x v = m) ∧ (∃ x : C, G x ∧ gap x v = -m) := by
    obtain ⟨_,_,m,hm,_,hs⟩ := align b v hv
    refine ⟨m,hm,hs,(gap_image_iff b v hv m).mpr ?_,(gap_image_iff b v hv (-m)).mpr ?_⟩
    · rw [hs]
      exact TreeR.le_refl _
    · rw [neg_mul,mul_neg,neg_neg,hs]
      exact TreeR.le_refl _

private theorem score_positive {y : F} (h : y*y < 𝟙) : 𝟘 < (𝟙+y)*c109Half := by
    have ht := TreeR.add_lt_add_right (-(y*y)) h
    rw [add_neg_cancel] at ht
    have hs := c109_pos_add (c109_mul_self_nonneg (𝟙+y)) ht
    have he : (𝟙+y)*(𝟙+y)+(𝟙+ -(y*y)) = (𝟙+y)*(𝟙+𝟙) := by
        let Y := PE.var o
        let A := PE.one + Y
        exact polyCheck_sound (lookup [y]) (show polyCheck
            (A*A+(PE.one+ -(Y*Y))) (A*(PE.one+PE.one)) = true from by decide +kernel)
    rw [he] at hs
    exact TreeR.mul_pos (c109_pos_of_mul_pos
        (c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one) hs) c109_half_pos

theorem all_terminal_positive (b : TreeN) (v x : C)
        (hv : MomentSpec (R b) (rotor b) v) (hx : G x) :
        𝟘 < (𝟙 + gap x v)*c109Half ∧ 𝟘 < (𝟙 + -gap x v)*c109Half := by
    have h := TreeR.lt_of_le_of_lt (gap_bound x v hx) (MomentGap.rotor_moment_strict b v hv)
    exact ⟨score_positive h,score_positive (by rw [neg_mul,mul_neg,neg_neg]; exact h)⟩

theorem quiet_scores_limit (p : N) (c : SixArm.Site) (b : TreeN) (x v : C)
        (hx : G x) (hv : MomentSpec (R b) (rotor b) v) :
        ConvergesTo (SixArm.score p c b (rotor b) plus (SixArm.prepare p c x)) ((𝟙+gap x v)*c109Half) ∧
        ConvergesTo (SixArm.score p c b (rotor b) minus (SixArm.prepare p c x)) ((𝟙+ -gap x v)*c109Half) := by
    have hl := fun n => (SixArm.snapshot p c b _ (rotor_unit b) x hx n).1
    have hr := fun n => (SixArm.snapshot p c b _ (rotor_unit b) x hx n).2
    rw [funext hl,funext hr]
    exact fixed_register_limit b x _ v (rotor_unit b) hv

theorem actual_gap_image (p : N) (c : SixArm.Site) (b : TreeN) (y : F) :
        (∃ x : C, G x ∧
          ConvergesTo (SixArm.score p c b (rotor b) plus (SixArm.prepare p c x)) ((𝟙+y)*c109Half) ∧
          ConvergesTo (SixArm.score p c b (rotor b) minus (SixArm.prepare p c x)) ((𝟙+ -y)*c109Half)) ↔
        factor b*(y*y) ≤ 𝟙 + -R b := by
    obtain ⟨v,hv⟩ := moment_exists_native b
    rw [← gap_image_scaled b v hv y]
    constructor
    · rintro ⟨x,hx,hL,_⟩
      have hh := TreeR.limit_unique (quiet_scores_limit p c b x v hx hv).1 hL
      have ht := congrArg (fun t : F => (t+t)+ -𝟙) hh
      change ((𝟙+gap x v)*c109Half+(𝟙+gap x v)*c109Half)+ -𝟙 =
          ((𝟙+y)*c109Half+(𝟙+y)*c109Half)+ -𝟙 at ht
      rw [← left_distrib,← left_distrib,c109_half_double,mul_one,mul_one,
          c109_add_neg_cancel_left,c109_add_neg_cancel_left] at ht
      exact ⟨x,hx,ht⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,quiet_scores_limit p c b x v hx hv⟩

theorem actual_quiet_tie (p : N) (c : SixArm.Site) (b : TreeN) :
        ∃ x : C, G x ∧
          ConvergesTo (SixArm.score p c b (rotor b) plus (SixArm.prepare p c x)) c109Half ∧
          ConvergesTo (SixArm.score p c b (rotor b) minus (SixArm.prepare p c x)) c109Half := by
    have h : factor b*(𝟘*𝟘) ≤ 𝟙 + -R b := by
        rw [mul_zero,mul_zero]
        exact TreeR.le_of_lt (emission_pos b)
    have hh := (actual_gap_image p c b 𝟘).mpr h
    rwa [neg_zero,add_zero,one_mul] at hh

theorem scaled_moment (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        momentDenominator (R b) (rotor b) = M (creal (factor b)) (r173RotationInv v) := by
    let d := momentDenominator (R b) (rotor b)
    have h : 𝟙 + -R b = D v*factor b := MomentGap.rotor_moment b v hv
    have hs : 𝟘 < D v := c109_pos_of_mul_pos (factor_pos b) (by rw [← h]; exact emission_pos b)
    have hu : M v (r173RotationInv v) = creal (D v) := c106_mul_conj v
    have hh := congrArg (fun z => M z (r173RotationInv v)) hv
    change M (M d v) (r173RotationInv v) = M (creal (𝟙 + -R b)) (r173RotationInv v) at hh
    rw [r173Rotation_mul_assoc,hu,r173Rotation_mul_comm d,h,creal_mul,r173Rotation_mul_assoc] at hh
    obtain ⟨i,_,hi⟩ := positive_inverse _ hs
    have hl := congrArg (M (creal i)) hh
    rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,← creal_mul,hi,
        r173Rotation_mul_comm (creal 𝟙) d,r173Rotation_mul_comm (creal 𝟙) (M _ _)] at hl
    change M d U = M _ U at hl
    rwa [r173Rotation_mul_one,r173Rotation_mul_one] at hl

theorem moment_re_pos (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        𝟘 < v.1 := by
    have hh := denominator_re_pos b
    rw [scaled_moment b v hv,creal_scale] at hh
    apply c109_pos_of_mul_pos (factor_pos b)
    rw [mul_comm]
    exact hh

theorem beta_orientation (b : TreeN) : 𝟘 < -cl104Beta b := by
    have hn : 𝟘 ≤ -cl104Beta b := (c109_Q_data b ⟨o, TreeN.zero_lt_succ _⟩).2.1
    apply pos_of_pos_square _ hn
    rw [r67C_id7,cl104_beta_sq_rational,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)

theorem moment_im_orientation (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        𝟘 < -v.2 := by
    have h1 := TreeR.mul_pos (native_outlet_amplitude_pos b) (beta_orientation b)
    have h2 := TreeR.mul_pos (beta_orientation b) (native_outlet_amplitude_pos b)
    have hh : 𝟘 < (momentDenominator (R b) (rotor b)).2 := by
        rw [momentDenominator,creal_scale]
        change 𝟘 < 𝟘 + -(R b*(cl104Beta b*cl104A b + cl104A b*cl104Beta b))
        rw [zero_add,← mul_neg,neg_add,← neg_mul,← mul_neg]
        exact TreeR.mul_pos (native_outlet_survival_interval b).1
            (c109_pos_add (TreeR.le_of_lt h2) h1)
    rw [scaled_moment b v hv,creal_scale] at hh
    apply c109_pos_of_mul_pos (factor_pos b)
    rw [mul_comm]
    exact hh

def quarter : C := (𝟘,𝟙)

theorem quarter_unit : G quarter := by
    change (𝟘 : F)*𝟘+𝟙*𝟙=𝟙
    rw [zero_mul,zero_add,one_mul]

theorem default_signs (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        gap U v < 𝟘 ∧ 𝟘 < gap quarter v := by
    have h := moment_im_orientation b v hv
    constructor
    · rw [gap,csq,r173Rotation_mul_one,r173Rotation_mul_comm U v,r173Rotation_mul_one]
      have hh := TreeR.add_lt_add_right v.2 h
      rwa [zero_add,neg_add_cancel] at hh
    · change 𝟘 < (𝟙*𝟘 + 𝟘*𝟙)*v.1 + (𝟘*𝟘 + -(𝟙*𝟙))*v.2
      rw [one_mul,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add,one_mul,neg_mul,one_mul]
      exact h

def leftEnd (x v : C) : F := (𝟙+gap x v)*c109Half
def rightEnd (x v : C) : F := (𝟙+ -gap x v)*c109Half

theorem end_gap (x v : C) : leftEnd x v + -rightEnd x v = gap x v := by
    have he : leftEnd x v + -rightEnd x v = gap x v*(c109Half+c109Half) := by
        let Y := PE.var o
        let H := PE.var (s o)
        exact polyCheck_sound (lookup [gap x v,c109Half]) (show polyCheck
            ((PE.one+Y)*H+ -((PE.one+ -Y)*H)) (Y*(H+H)) = true from by decide +kernel)
    rw [he,c109_half_double,mul_one]

theorem end_sum (x v : C) : leftEnd x v + rightEnd x v = 𝟙 := by
    rw [leftEnd,rightEnd,← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,
        right_distrib,one_mul,c109_half_double]

theorem end_tie_iff (x v : C) : leftEnd x v = rightEnd x v ↔ gap x v = 𝟘 := by
    constructor
    · intro h
      rw [← end_gap,h,add_neg_cancel]
    · intro h
      rw [leftEnd,rightEnd,h,neg_zero]

end CNNA.QuietTerminal
