import AngleRadianLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.PaperFNativeSampling LocalStar.SComplex
namespace CNNA.D2RadianSymmetry
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "two" => D2AngleRefinement.two
local notation "gd" => D2AngleGlobal.ground

theorem upper_sign (z : C) (h : 𝟘≤z.2) : 𝟘≤gd true z (s o) := by
    unfold D2AngleGlobal.ground
    rw [ref_one]
    exact h

theorem upper_sign_rev (z : C) (h : 𝟘≤gd true z (s o)) : 𝟘≤z.2 := by
    unfold D2AngleGlobal.ground at h
    rwa [ref_one] at h

theorem two_left_cancel {a b : F} (h : two*a=two*b) : a=b := by
    have hh := congrArg (fun x : F => halfR*x) h
    rwa [← mul_assoc,half_two,one_mul,← mul_assoc,half_two,one_mul] at hh

theorem square_coord (z : C) :
        two*(z.1*z.1)=D z+(M z z).1 ∧ two*(z.2*z.2)=D z + -(M z z).1 := by
    let A := PE.var o
    let B := PE.var (s o)
    let T := PE.one+PE.one
    constructor
    · exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
        (T*(A*A)) (A*A+B*B+(A*A+ -(B*B)))=true from by decide +kernel)
    · exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
        (T*(B*B)) (A*A+B*B + -(A*A+ -(B*B)))=true from by decide +kernel)

theorem upper_half_unique (w z : C) (hw : G w) (hz : G z) (hs : 𝟘≤z.2)
        (hr : 𝟘≤w.1) (hi : 𝟘≤w.2) (he : M w w=z) : w=half true z := by
    let v := half true z
    have hv := half_square true z hz (upper_sign z hs)
    have h₁ := square_coord w
    have h₂ := square_coord v
    rw [show D w=𝟙 from hw,he] at h₁
    rw [show D v=𝟙 from hv.1,hv.2] at h₂
    exact Prod.ext
      (r83C_nonneg_square_root_unique _ _ hr (half_re_nonneg true z) (two_left_cancel (h₁.1.trans h₂.1.symm)))
      (r83C_nonneg_square_root_unique _ _ hi (upper_sign_rev _ (half_sign true z)) (two_left_cancel (h₁.2.trans h₂.2.symm)))

theorem root_shift (i : Bool) (z : C) (k : TreeN) :
        rootAt i (half i z) k=rootAt i z (s k) := by
    induction k with
    | nil => rfl
    | cons h n ih =>
      cases h
      change half i (rootAt i (half i z) n)=half i (rootAt i z (s n))
      rw [ih]

theorem scaled_shift (i : Bool) (z : C) (k : TreeN) :
        scaled i z (s k)=two*scaled i (half i z) k := by
    unfold scaled
    rw [count_next,root_shift,mul_assoc]

theorem radian_resp (i : Bool) (z w : N) (hz : G (value z)) (hw : G (value w))
        (hs : 𝟘≤gd i (value z) (s o)) (ht : 𝟘≤gd i (value w) (s o)) (he : value z=value w) :
        radians i z hz hs=radians i w hw ht := by
    have h := radians_converges i z hz hs
    rw [he] at h
    exact TreeR.limit_unique h (radians_converges i w hw ht)

theorem radian_half (i : Bool) (z w : N) (hz : G (value z)) (hw : G (value w))
        (hs : 𝟘≤gd i (value z) (s o)) (ht : 𝟘≤gd i (value w) (s o)) (he : value w=half i (value z)) :
        radians i z hz hs=two*radians i w hw ht := by
    have h := radians_converges i z hz hs
    have h' : ConvergesTo (fun k => scaled i (value z) (s k)) (radians i z hz hs) := by
      intro k
      obtain ⟨j,hj⟩ := h k
      exact ⟨j,fun n hn => hj (s n) (TreeN.le_trans hn (TreeN.le_succ n))⟩
    have h'' := TreeR.converges_mul (omegaRealConverges_constant two) (radians_converges i w hw ht)
    have hh : (fun k => scaled i (value z) (s k)) = fun k => two*scaled i (value w) k := by
      funext k
      rw [he,scaled_shift]
    rw [hh] at h'
    exact TreeR.limit_unique h' h''

def halfCircleName : N := (constSeq (-𝟙),constSeq 𝟘)
def halfCircle : C := (-(𝟙:F),𝟘)
theorem half_circle_name : value halfCircleName=halfCircle := by
    unfold value halfCircleName halfCircle
    change (ofQ (-𝟙),ofQ 𝟘)=_
    rw [ofQ_neg,ofQ_one,ofQ_zero]

theorem half_circle_unit : G halfCircle := by
    change (-𝟙:F)*(-𝟙)+𝟘*𝟘=𝟙
    rw [neg_mul_neg,mul_one,zero_mul,add_zero]

theorem half_circle_sign : 𝟘≤gd true halfCircle (s o) := upper_sign _ (TreeR.le_refl _)

theorem pi_unit : G (value halfCircleName) := by rw [half_circle_name]; exact half_circle_unit
theorem pi_sign : 𝟘≤gd true (value halfCircleName) (s o) := by rw [half_circle_name]; exact half_circle_sign

def pi : F := radians true halfCircleName pi_unit pi_sign

theorem radians_nonneg (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        𝟘≤radians i z hz hs :=
    omegaConverges_ge_of_eventual_bound _ _ _ (radians_converges i z hz hs) o
      (fun k _ => scaled_nonneg i (value z) hz hs k)

theorem pi_half : half true halfCircle=(𝟘,𝟙) := by
    let w : C := (𝟘,𝟙)
    have hw : G w := by change (𝟘:F)*𝟘+𝟙*𝟙=𝟙; rw [zero_mul,mul_one,zero_add]
    have he : M w w=halfCircle := by
      apply Prod.ext
      · change (𝟘:F)*𝟘+ -(𝟙*𝟙)= -𝟙
        rw [zero_mul,mul_one,zero_add]
      · change (𝟙:F)*𝟘+𝟘*𝟙=𝟘
        rw [mul_zero,zero_mul,add_zero]
    exact (upper_half_unique w halfCircle hw half_circle_unit (TreeR.le_refl _) (TreeR.le_refl _)
      (TreeR.le_of_lt TreeR.zero_lt_one) he).symm

theorem pi_pos : 𝟘<pi := by
    have h := radians_converges true halfCircleName pi_unit pi_sign
    have hl := omegaConverges_ge_of_eventual_bound _ _ _ h (s o) (fun k hk =>
      by
        obtain ⟨d,hd⟩ := TreeN.exists_of_le hk
        rw [hd]
        exact (scaled_tail true (value halfCircleName) pi_unit pi_sign (s o) d).1)
    have he : scaled true (value halfCircleName) (s o)=two := by
      rw [half_circle_name,scaled_shift,pi_half,scaled_zero]
      change two*𝟙=two
      rw [mul_one]
    rw [he] at hl
    have ht : 𝟘<two := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one
    exact TreeR.lt_of_lt_of_le ht hl

def flip (z : C) : C := (-z.1,z.2)
def flipName (z : N) : N := (negSeq z.1,z.2)
theorem flip_name (z : N) : value (flipName z)=flip (value z) := rfl
theorem flip_unit (z : C) (hz : G z) : G (flip z) := by
    change (-z.1)*(-z.1)+z.2*z.2=𝟙
    rwa [neg_mul_neg]

theorem flip_product (z : C) (hz : G z) : M z (flip z)=halfCircle := by
    apply Prod.ext
    · change z.1*(-z.1) + -(z.2*z.2)= -𝟙
      rw [mul_neg,← neg_add]
      exact congrArg Neg.neg hz
    · change z.2*(-z.1)+z.1*z.2=𝟘
      rw [mul_neg,mul_comm z.2 z.1,neg_add_cancel]

theorem flip_half (z : C) (hz : G z) : half true (flip z)=((half true z).2,(half true z).1) := by
    have hh := unit_modulus (flip z) (flip_unit z hz)
    have h := unit_modulus z hz
    apply Prod.ext
    · change r84C_sqrtR ((r86D_complexModulus (flip z) + -z.1)*halfR)= r84C_sqrtR ((r86D_complexModulus z+ -z.1)*halfR)
      rw [hh,h]
    · change r84C_sqrtR ((r86D_complexModulus (flip z) + -(-z.1))*halfR)= r84C_sqrtR ((r86D_complexModulus z+z.1)*halfR)
      rw [hh,h,neg_neg]

theorem flip_half_product (z : C) (hz : G z) (hs : 𝟘≤z.2) : M (half true z) (half true (flip z))=half true halfCircle := by
    rw [pi_half,flip_half z hz]
    let w := half true z
    have hw := (half_square true z hz (upper_sign z hs)).1
    apply Prod.ext
    · change w.1*w.2+ -(w.2*w.1)=𝟘
      rw [mul_comm w.2 w.1,add_neg_cancel]
    · change w.2*w.2+w.1*w.1=𝟙
      rw [add_comm]
      exact hw

theorem square_mul_comm (a b : C) : M (M a b) (M a b)=M (M a a) (M b b) := by
    rw [← r173Rotation_mul_assoc, r173Rotation_mul_assoc a b a, r173Rotation_mul_comm b a,← r173Rotation_mul_assoc, r173Rotation_mul_assoc]

theorem half_circle_im_pos (k : TreeN) : 𝟘<(rootAt true halfCircle (s k)).2 := by
    have he : halfCircle.1<𝟙 := by
      change -(𝟙:F)<𝟙
      have hh := TreeR.neg_le_neg (TreeR.le_of_lt TreeR.zero_lt_one (K:=QStar))
      rw [neg_zero] at hh
      exact TreeR.lt_of_le_of_lt hh TreeR.zero_lt_one
    have h := (rootAt_short true halfCircle half_circle_unit he half_circle_sign k).2 (s o) (TreeN.zero_lt_succ _) (count_gt_one k)
    unfold D2AngleGlobal.ground at h
    rwa [ref_one] at h

theorem flip_root_product (z : C) (hz : G z) (hs : 𝟘≤z.2) (k : TreeN) :
        M (rootAt true z k) (rootAt true (flip z) k)=rootAt true halfCircle k := by
    induction k with
    | nil => exact flip_product z hz
    | cons h j ih =>
      cases h
      cases j with
      | nil => exact flip_half_product z hz hs
      | cons h j =>
        cases h
        let a := rootAt true z (s (s j))
        let b := rootAt true (flip z) (s (s j))
        let w := M a b
        let v := rootAt true halfCircle (s j)
        have ha := rootAt_spec true z hz (upper_sign z hs) (s (s j))
        have hb := rootAt_spec true (flip z) (flip_unit z hz) (upper_sign _ hs) (s (s j))
        have hw : G w := r173Rotation_mul_unit a b ha.1 hb.1
        have hv := rootAt_spec true halfCircle half_circle_unit half_circle_sign (s j)
        have hae := (half_square true (rootAt true z (s j))
          (rootAt_spec true z hz (upper_sign z hs) (s j)).1
          (rootAt_spec true z hz (upper_sign z hs) (s j)).2.1).2
        have hbe := (half_square true (rootAt true (flip z) (s j))
          (rootAt_spec true (flip z) (flip_unit z hz) (upper_sign _ hs) (s j)).1
          (rootAt_spec true (flip z) (flip_unit z hz) (upper_sign _ hs) (s j)).2.1).2
        have he : M w w=v := by
          unfold w
          rw [square_mul_comm]
          change M (M a a) (M b b)=v
          rw [show M a a=rootAt true z (s j) from hae,show M b b=rootAt true (flip z) (s j) from hbe]
          exact ih
        have hai : 𝟘≤a.2 := upper_sign_rev _ ha.2.1
        have hbi : 𝟘≤b.2 := upper_sign_rev _ hb.2.1
        have har : 𝟘≤a.1 := half_re_nonneg true _
        have hbr : 𝟘≤b.1 := half_re_nonneg true _
        have hwi : 𝟘≤w.2 := c109_add_nonneg (c109_mul_nonneg hai hbr) (c109_mul_nonneg har hbi)
        have hwr : 𝟘≤w.1 := by
          apply TreeR.le_of_not_lt
          intro h
          have hh := TreeR.mul_le_mul_of_nonneg_left hwi (TreeR.le_of_lt h)
          rw [mul_zero] at hh
          have h' := TreeR.add_le_add hh hh
          rw [zero_add] at h'
          have he' : w.2*w.1+w.2*w.1=v.2 := by
            have he' := congrArg Prod.snd he
            change w.2*w.1+w.1*w.2=v.2 at he'
            rwa [mul_comm w.1 w.2] at he'
          rw [he'] at h'
          exact TreeR.not_lt_of_le h' (half_circle_im_pos j)
        exact upper_half_unique w v hw hv.1 (upper_sign_rev _ hv.2.1) hwr hwi he

theorem radian_complement (z : N) (hz : G (value z)) (hs : 𝟘≤gd true (value z) (s o))
        (hf : G (value (flipName z))) (ht : 𝟘≤gd true (value (flipName z)) (s o)) :
        radians true z hz hs+radians true (flipName z) hf ht=pi := by
    have h₁ := radians_converges true z hz hs
    have h₂ := radians_converges true (flipName z) hf ht
    have hc₁ := (root_at_converges true (value z) hz hs).1
    have hc₂ := (root_at_converges true (value (flipName z)) hf ht).1
    have h := TreeR.converges_add (TreeR.converges_mul h₁ hc₂) (TreeR.converges_mul h₂ hc₁)
    change ConvergesTo _ (radians true z hz hs*𝟙+radians true (flipName z) hf ht*𝟙) at h
    rw [mul_one,mul_one] at h
    have he : (fun k => scaled true (value z) k*(rootAt true (value (flipName z)) k).1+
        scaled true (value (flipName z)) k*(rootAt true (value z) k).1) =
        scaled true (value halfCircleName) := by
      funext k
      rw [half_circle_name]
      unfold scaled
      rw [← flip_root_product (value z) hz (upper_sign_rev _ hs) k,← flip_name]
      rw [ordinate_mul]
      let A := PE.var o
      let X := PE.var (s o)
      let Y := PE.var (s (s o))
      let C₁ := PE.var (s (s (s o)))
      let C₂ := PE.var (s (s (s (s o))))
      exact polyCheck_sound (lookup [num (count k),ordinate true (rootAt true (value z) k),ordinate true (rootAt true (value (flipName z)) k),
        (rootAt true (value z) k).1,(rootAt true (value (flipName z)) k).1]) (show polyCheck
        ((A*X)*C₂+(A*Y)*C₁) (A*(C₁*Y+C₂*X))=true from by decide +kernel)
    rw [he] at h
    exact TreeR.limit_unique h (radians_converges true halfCircleName pi_unit pi_sign)

theorem two_pos : (𝟘:F)<two := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one

theorem half_re_mono (i j : Bool) (z w : C) (hz : G z) (hw : G w)
        (hs : 𝟘≤gd i z (s o)) (ht : 𝟘≤gd j w (s o)) (he : z.1≤w.1) :
        (half i z).1≤(half j w).1 := by
    have h₁ := half_square i z hz hs
    have h₂ := half_square j w hw ht
    have hA := (square_coord (half i z)).1
    have hB := (square_coord (half j w)).1
    rw [show D (half i z)=𝟙 from h₁.1,h₁.2] at hA
    rw [show D (half j w)=𝟙 from h₂.1,h₂.2] at hB
    apply r67C_le_of_sq_le _ _ (half_re_nonneg j w)
    apply mul_le_reflect two_pos
    rw [hA,hB]
    exact TreeR.add_le_add_left _ he

theorem half_y_anti (i j : Bool) (z w : C) (hz : G z) (hw : G w)
        (hs : 𝟘≤gd i z (s o)) (ht : 𝟘≤gd j w (s o)) (he : z.1≤w.1) :
        ordinate j (half j w)≤ordinate i (half i z) := by
    have h₁ := half_square i z hz hs
    have h₂ := half_square j w hw ht
    have hA := (square_coord (half i z)).2
    have hB := (square_coord (half j w)).2
    rw [show D (half i z)=𝟙 from h₁.1,h₁.2] at hA
    rw [show D (half j w)=𝟙 from h₂.1,h₂.2] at hB
    apply r67C_le_of_sq_le _ _ (by rw [ordinate_ground]; exact half_sign i z)
    rw [ordinate_sq,ordinate_sq]
    apply mul_le_reflect two_pos
    rw [hA,hB]
    exact TreeR.add_le_add_left _ (TreeR.neg_le_neg he)

theorem root_re_mono (i j : Bool) (z w : C) (hz : G z) (hw : G w)
        (hs : 𝟘≤gd i z (s o)) (ht : 𝟘≤gd j w (s o)) (he : z.1≤w.1) (k : TreeN) :
        (rootAt i z k).1≤(rootAt j w k).1 := by
    induction k with
    | nil => exact he
    | cons h n ih =>
      cases h
      have ha := rootAt_spec i z hz hs n
      have hb := rootAt_spec j w hw ht n
      exact half_re_mono i j _ _ ha.1 hb.1 ha.2.1 hb.2.1 ih

theorem scaled_anti (i j : Bool) (z w : C) (hz : G z) (hw : G w)
        (hs : 𝟘≤gd i z (s o)) (ht : 𝟘≤gd j w (s o)) (he : z.1≤w.1) (k : TreeN) (hk : P o k) :
        scaled j w k≤scaled i z k := by
    cases k with
    | nil => exact False.elim (TreeN.lt_irrefl _ hk)
    | cons h k =>
      cases h
      have ha := rootAt_spec i z hz hs k
      have hb := rootAt_spec j w hw ht k
      have hy := half_y_anti i j _ _ ha.1 hb.1 ha.2.1 hb.2.1 (root_re_mono i j z w hz hw hs ht he k)
      exact TreeR.mul_le_mul_of_nonneg_left (CNNA.D2Radian.num_nonneg (count (s k))) hy

theorem radian_anti (i j : Bool) (z w : N) (hz : G (value z)) (hw : G (value w))
        (hs : 𝟘≤gd i (value z) (s o)) (ht : 𝟘≤gd j (value w) (s o)) (he : (value z).1≤(value w).1) :
        radians j w hw ht≤radians i z hz hs := by
    have hc := TreeR.converges_add (radians_converges i z hz hs) (TreeR.converges_neg (radians_converges j w hw ht))
    have h := omegaConverges_ge_of_eventual_bound _ _ _ hc (s o) (fun k hk =>
      by
        have h := TreeR.add_le_add_right (-scaled j (value w) k)
          (scaled_anti i j (value z) (value w) hz hw hs ht he k (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hk))
        rwa [add_neg_cancel] at h)
    have hh := TreeR.add_le_add_right (radians j w hw ht) h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hh

theorem radian_same_re (i j : Bool) (z w : N) (hz : G (value z)) (hw : G (value w))
        (hs : 𝟘≤gd i (value z) (s o)) (ht : 𝟘≤gd j (value w) (s o)) (he : (value z).1=(value w).1) :
        radians i z hz hs=radians j w hw ht :=
    TreeR.le_antisymm (radian_anti j i w z hw hz ht hs (by rw [he]; exact TreeR.le_refl _))
      (radian_anti i j z w hz hw hs ht (by rw [he]; exact TreeR.le_refl _))

end CNNA.D2RadianSymmetry
