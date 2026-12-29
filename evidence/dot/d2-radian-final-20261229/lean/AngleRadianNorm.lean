import AngleRadianSymmetry

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit CNNA.D2RadianSymmetry
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.PaperFNativeSampling LocalStar.SComplex
open CNNA.PaperEAngle CNNA.PaperFNativeBinary CNNA.PaperEWaiting.RealAngle CNNA.PaperEWaiting.RealAngleModulus
namespace CNNA.D2RadianNorm
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "Q" => QStar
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

theorem clipOrder : -(𝟙:Q)≤𝟙 := TOField.le_trans
    (by rw [← neg_zero]; exact TOField.neg_le_neg (TOField.le_of_lt TOField.zero_lt_one))
    (TOField.le_of_lt TOField.zero_lt_one)

def clipName (c : CSeq Q) : CSeq Q := Scalar.clampSeq clipOrder c
def fromRealName (c : CSeq Q) : N :=
    let x := clipName c
    (x,sqrtName (addSeq (constSeq 𝟙) (negSeq (mulSeq x x))))

theorem clipped_name (c : CSeq Q) : mkR (clipName c)=clipped c := rfl
theorem from_real_coords (c : CSeq Q) :
        value (fromRealName c)=(clipped c,r84C_sqrtR (𝟙 + -(clipped c*clipped c))) := by
    apply Prod.ext
    · exact clipped_name c
    · change mkR (sqrtName (addSeq (constSeq 𝟙) (negSeq (mulSeq (clipName c) (clipName c)))))=_
      rw [sqrt_name,← add_mk,← neg_mk,← mul_mk,clipped_name]
      rfl

theorem from_real_unit (c : CSeq Q) : G (value (fromRealName c)) := by
    rw [from_real_coords]
    let x := clipped c
    have h := r67C_sq_le_of_abs_le x 𝟙 (clipped_range c).2 (by
      have hh := TreeR.neg_le_neg (clipped_range c).1
      rwa [neg_neg] at hh)
    rw [mul_one] at h
    have h0 := TreeR.add_le_add_right (𝟙:F) (TreeR.neg_le_neg h)
    rw [neg_add_cancel,add_comm] at h0
    change x*x+r84C_sqrtR (𝟙 + -(x*x))*r84C_sqrtR (𝟙 + -(x*x))=𝟙
    rw [r84C_sqrtR_square _ h0,add_left_comm,add_neg_cancel,add_zero]

theorem from_real_sign (c : CSeq Q) : 𝟘≤gd true (value (fromRealName c)) (s o) := by
    apply upper_sign
    rw [from_real_coords]
    change 𝟘≤r84C_sqrtR (𝟙 + -(clipped c*clipped c))
    exact r84C_sqrtR_nonneg _

def quadName (x : Quad) : CSeq Q := addSeq (constSeq x.1) (mulSeq (constSeq x.2) r162SqrtSevenCSeq)
theorem quad_name (x : Quad) : mkR (quadName x)=eval x := rfl
def quadUpper (x : Quad) : N := fromRealName (quadName x)
theorem quad_unit (x : Quad) : G (value (quadUpper x)) := from_real_unit _
theorem quad_sign (x : Quad) : 𝟘≤gd true (value (quadUpper x)) (s o) := from_real_sign _
theorem quad_re (x : Quad) (hx : Inside x) : (value (quadUpper x)).1=eval x := by
    change mkR (clipName (quadName x))=eval x
    rw [clipped_name]
    unfold clipped
    rw [quad_name,clamp_inside _ hx]

def quadRad (x : Quad) : F := radians true (quadUpper x) (quad_unit x) (quad_sign x)

theorem radian_upper_bound (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        radians i z hz hs≤pi := by
    apply radian_anti true i halfCircleName z pi_unit hz pi_sign hs
    rw [half_circle_name]
    change -(𝟙:F)≤(value z).1
    have hh := TreeR.neg_le_neg (unit_coord_bounds (value z) hz).2.1
    rwa [neg_neg] at hh

theorem sq_name_unit (z : N) (hz : G (value z)) : G (value (mulName z z)) := by
    rw [mul_name]
    exact r173Rotation_mul_unit _ _ hz hz

theorem sq_name_sign (z : N) (hr : 𝟘≤(value z).1) (hs : 𝟘≤gd true (value z) (s o)) :
        𝟘≤gd true (value (mulName z z)) (s o) := by
    apply upper_sign
    rw [mul_name]
    exact c109_add_nonneg (c109_mul_nonneg (upper_sign_rev _ hs) hr) (c109_mul_nonneg hr (upper_sign_rev _ hs))

theorem radian_double (z : N) (hz : G (value z)) (hs : 𝟘≤gd true (value z) (s o)) (hr : 𝟘≤(value z).1) :
        radians true (mulName z z) (sq_name_unit z hz) (sq_name_sign z hr hs)=two*radians true z hz hs := by
    apply radian_half
    rw [mul_name]
    exact upper_half_unique (value z) (M (value z) (value z)) hz (r173Rotation_mul_unit _ _ hz hz)
      (upper_sign_rev _ (by rw [← mul_name]; exact sq_name_sign z hr hs)) hr (upper_sign_rev _ hs) rfl

theorem real_square_eval (x : Quad) (hx : Inside x) :
        (M (value (quadUpper x)) (value (quadUpper x))).1=eval (T x) := by
    let u := value (quadUpper x)
    have h := quad_unit x
    have he : (M u u).1=u.1*u.1+u.1*u.1+ -D u := by
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [u.1,u.2]) (show polyCheck
        (X*X+ -(Y*Y)) (X*X+X*X+ -(X*X+Y*Y))=true from by decide +kernel)
    rw [he,show D u=𝟙 from h,show u.1=eval x from quad_re x hx,eval_T]

theorem quad_right (x : Quad) (hx : Inside x) (hr : 𝟘≤eval x) :
        quadRad (T x)=two*quadRad x := by
    let z := quadUpper x
    have h : 𝟘≤(value z).1 := by rw [quad_re x hx]; exact hr
    have hh := radian_double z (quad_unit x) (quad_sign x) h
    have he : (value (quadUpper (T x))).1=(value (mulName z z)).1 := by
      rw [quad_re (T x) (inside_T x hx),mul_name,real_square_eval x hx]
    have h' := radian_same_re true true (quadUpper (T x)) (mulName z z)
      (quad_unit (T x)) (sq_name_unit z (quad_unit x)) (quad_sign (T x)) (sq_name_sign z h (quad_sign x)) he
    exact h'.trans hh

theorem quad_flip_unit (x : Quad) : G (value (flipName (quadUpper x))) := by
    rw [flip_name]; exact flip_unit _ (quad_unit x)

theorem quad_flip_sign (x : Quad) : 𝟘≤gd true (value (flipName (quadUpper x))) (s o) := by
    apply upper_sign
    rw [flip_name]
    change 𝟘≤(value (quadUpper x)).2
    exact upper_sign_rev _ (quad_sign x)

theorem quad_left (x : Quad) (hx : Inside x) (hr : eval x≤𝟘) :
        quadRad (T x)=two*(pi + -quadRad x) := by
    let z := quadUpper x
    let w := flipName z
    have h : 𝟘≤(value w).1 := by
      rw [flip_name]
      change 𝟘≤-((value z).1)
      rw [quad_re x hx]
      have hh := TreeR.neg_le_neg hr
      rwa [neg_zero] at hh
    have hw := quad_flip_unit x
    have hs := quad_flip_sign x
    have hh := radian_double w hw hs h
    have he : (value (quadUpper (T x))).1=(value (mulName w w)).1 := by
      rw [quad_re (T x) (inside_T x hx),mul_name,← real_square_eval x hx]
      change (M (value z) (value z)).1=(M (value w) (value w)).1
      rw [flip_name]
      change (value z).1*(value z).1 + -((value z).2*(value z).2)=
        (-((value z).1))*(-((value z).1)) + -((value z).2*(value z).2)
      rw [neg_mul_neg]
    have h' := radian_same_re true true (quadUpper (T x)) (mulName w w)
      (quad_unit (T x)) (sq_name_unit w hw) (quad_sign (T x)) (sq_name_sign w h hs) he
    have hc := radian_complement z (quad_unit x) (quad_sign x) hw hs
    have hv := congrArg (fun t : F => t + -quadRad x) hc
    change quadRad x+radians true w hw hs + -quadRad x=pi + -quadRad x at hv
    rw [add_right_comm,add_neg_cancel,zero_add] at hv
    rw [← hv]
    exact h'.trans hh

theorem half_agree : c109Half=halfR := by
    rw [← CNNA.PaperFNativeBinary.halfR_agree]
    rfl

theorem quad_radian_normalized (x : Quad) (hx : Inside x) : quadRad x=pi*A x := by
    obtain ⟨inv,hInv⟩ := TreeR.exists_inv_of_apart (Or.inr pi_pos : RApart pi 𝟘)
    have hInv' : inv*pi=𝟙 := by rwa [mul_comm]
    have hi : 𝟘<inv := c109_pos_of_mul_pos pi_pos (by rw [hInv']; exact TreeR.zero_lt_one)
    let B₀ := fun x : Quad => inv*quadRad x
    have hb : Characterization B₀ := by
      constructor
      · intro x hx'
        refine ⟨c109_mul_nonneg (TreeR.le_of_lt hi) (radians_nonneg true _ (quad_unit x) (quad_sign x)),?_⟩
        have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hi) (radian_upper_bound true _ (quad_unit x) (quad_sign x))
        rwa [hInv'] at h
      · intro y hy hr
        have h := quad_left y hy (TreeR.le_of_lt hr)
        change inv*quadRad y=𝟙 + -(c109Half*(inv*quadRad (T y)))
        rw [h,half_agree]
        have he : halfR*(inv*(two*(pi + -quadRad y)))=inv*(pi + -quadRad y) := by
          rw [← mul_assoc,mul_comm halfR inv,mul_assoc,← mul_assoc halfR,half_two,one_mul]
        rw [he,left_distrib,hInv',mul_neg,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
      · intro y hy hr
        have h := quad_right y hy hr
        change inv*quadRad y=c109Half*(inv*quadRad (T y))
        rw [h,half_agree,← mul_assoc,mul_comm halfR inv,mul_assoc,← mul_assoc halfR,half_two,one_mul]
    have hu := CNNA.PaperEAngle.unique B₀ hb x hx
    have h := congrArg (fun t : F => pi*t) hu
    change pi*(inv*quadRad x)=pi*A x at h
    rwa [← mul_assoc,hInv,one_mul] at h

theorem rational_below (x : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙) (k : TreeN) :
        ∃ p : Q, Inside (qconst p) ∧ ofQ p≤x ∧ RClose x (ofQ p) (eps k) := by
    let e : F := ofQ (eps (K := QStar) k)
    have he : 𝟘<e := by unfold e; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
    have hen : -e<𝟘 := by
      have hh := TreeR.add_lt_add_right (-e) he
      rwa [zero_add,add_neg_cancel] at hh
    have hh := TreeR.add_lt_add_right x hen
    rw [zero_add,add_comm _ x] at hh
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between hh
    have hqL : x≤ofQ q+e := by
      have ht := TreeR.add_lt_add_right e hq
      rw [add_assoc,neg_add_cancel,add_zero] at ht
      exact TreeR.le_of_lt ht
    let p : Q := if q≤ -𝟙 then -𝟙 else q
    have hP : ofQ q≤ofQ p ∧ -(𝟙:F)≤ofQ p ∧ ofQ p≤x := by
      unfold p
      split
      · next h =>
        rw [ofQ_neg,ofQ_one]
        exact ⟨by rw [← ofQ_one,← ofQ_neg]; exact ofQ_le_ofQ h,TreeR.le_refl _,hx.1⟩
      · next h =>
        have hqneg : -(𝟙:Q)≤q := by
          exact TOField.le_of_lt ((TOField.lt_or_le (-𝟙:Q) q).resolve_right h)
        refine ⟨TreeR.le_refl _,?_,TreeR.le_of_lt hq'⟩
        rw [← ofQ_one,← ofQ_neg]
        exact ofQ_le_ofQ hqneg
    refine ⟨p,?_,hP.2.2,?_⟩
    · unfold Inside
      rw [eval_const]
      exact ⟨hP.2.1,TreeR.le_trans hP.2.2 hx.2⟩
    · constructor
      · exact TreeR.le_trans hqL (TreeR.add_le_add_right e hP.1)
      · have ht := TreeR.add_le_add_left x (TreeR.le_of_lt he)
        rw [add_zero] at ht
        exact TreeR.le_trans hP.2.2 ht

theorem rational_above (x : F) (hx : -(𝟙:F)≤x ∧ x≤𝟙) (k : TreeN) :
        ∃ p : Q, Inside (qconst p) ∧ x≤ofQ p ∧ RClose x (ofQ p) (eps k) := by
    let e : F := ofQ (eps (K := QStar) k)
    have he : 𝟘<e := by unfold e; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
    have hh := TreeR.add_lt_add_right x he
    rw [zero_add,add_comm _ x] at hh
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between hh
    let p : Q := if 𝟙≤q then 𝟙 else q
    have hP : x≤ofQ p ∧ ofQ p≤𝟙 ∧ ofQ p≤ofQ q := by
      unfold p
      split
      · next h =>
        rw [ofQ_one]
        exact ⟨hx.2,TreeR.le_refl _,by rw [← ofQ_one]; exact ofQ_le_ofQ h⟩
      · next h =>
        have h' : q≤(𝟙:Q) := TOField.le_of_lt ((TOField.lt_or_le q (𝟙:Q)).resolve_right h)
        refine ⟨TreeR.le_of_lt hq,?_,TreeR.le_refl _⟩
        rw [← ofQ_one]
        exact ofQ_le_ofQ h'
    refine ⟨p,?_,hP.1,?_⟩
    · unfold Inside
      rw [eval_const]
      exact ⟨TreeR.le_trans hx.1 hP.1,hP.2.1⟩
    · constructor
      · have ht := TreeR.add_le_add_left (ofQ p) (TreeR.le_of_lt he)
        rw [add_zero] at ht
        exact TreeR.le_trans hP.1 ht
      · exact TreeR.le_trans hP.2.2 (TreeR.le_of_lt hq')

theorem quad_rational_angle (p : Q) (hp : Inside (qconst p)) :
        quadRad (qconst p)=pi*normalizedAngle (ofQ p) := by
    rw [quad_radian_normalized _ hp,← CNNA.PaperEWaiting.RealAngle.agrees _ hp,eval_const]

theorem radian_normalized (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        radians i z hz hs=pi*normalizedAngle (value z).1 := by
    let x := (value z).1
    have hx : -(𝟙:F)≤x ∧ x≤𝟙 := ⟨by
      have h := TreeR.neg_le_neg (unit_coord_bounds (value z) hz).2.1
      rwa [neg_neg] at h, (unit_coord_bounds (value z) hz).1⟩
    obtain ⟨inv,hInv⟩ := TreeR.exists_inv_of_apart (Or.inr pi_pos : RApart pi 𝟘)
    have hInv' : inv*pi=𝟙 := by rwa [mul_comm]
    have hi : 𝟘<inv := c109_pos_of_mul_pos pi_pos (by rw [hInv']; exact TreeR.zero_lt_one)
    let R := inv*radians i z hz hs
    have h : R=normalizedAngle x := by
      apply TreeR.le_antisymm
      · apply TreeR.le_of_forall_le_add_eps
        intro k
        obtain ⟨p,hp,hpx,hc⟩ := rational_below x hx (CNNA.PaperEWaiting.RealAngleModulus.modulus k)
        have hP : -(𝟙:F)≤ofQ p ∧ ofQ p≤𝟙 := by
          unfold Inside at hp
          rwa [eval_const] at hp
        have hR := radian_anti true i (quadUpper (qconst p)) z (quad_unit _) hz (quad_sign _) hs
          (by rw [quad_re (qconst p) hp,eval_const]; exact hpx)
        change radians i z hz hs≤quadRad (qconst p) at hR
        rw [quad_rational_angle p hp] at hR
        have hR' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hi) hR
        rw [← mul_assoc,hInv',one_mul] at hR'
        exact TreeR.le_trans hR' (real_angle_modulus x (ofQ p) hx hP k hc).2
      · apply TreeR.le_of_forall_le_add_eps
        intro k
        obtain ⟨p,hp,hpx,hc⟩ := rational_above x hx (CNNA.PaperEWaiting.RealAngleModulus.modulus k)
        have hP : -(𝟙:F)≤ofQ p ∧ ofQ p≤𝟙 := by
          unfold Inside at hp
          rwa [eval_const] at hp
        have hR := radian_anti i true z (quadUpper (qconst p)) hz (quad_unit _) hs (quad_sign _)
          (by rw [quad_re (qconst p) hp,eval_const]; exact hpx)
        change quadRad (qconst p)≤radians i z hz hs at hR
        rw [quad_rational_angle p hp] at hR
        have hR' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hi) hR
        rw [← mul_assoc,hInv',one_mul] at hR'
        exact TreeR.le_trans (real_angle_modulus x (ofQ p) hx hP k hc).1 (TreeR.add_le_add_right _ hR')
    have h' := congrArg (fun t : F => pi*t) h
    change pi*(inv*radians i z hz hs)=pi*normalizedAngle x at h'
    rwa [← mul_assoc,hInv,one_mul] at h'

theorem all_counts_bogenmass (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (fun n => num n*ordinate i (rootLimit i z n hz hs)) (pi*normalizedAngle (value z).1) := by
    rw [← radian_normalized i z hz hs]
    exact scaled_root_converges i z hz hs

end CNNA.D2RadianNorm
