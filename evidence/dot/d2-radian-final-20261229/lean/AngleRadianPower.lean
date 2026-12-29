import AngleRadian

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.PaperFNativeSampling LocalStar.SComplex
namespace CNNA.D2RadianPower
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
local notation "four" => D2AngleRefinement.four
local notation "gd" => D2AngleGlobal.ground

theorem power_unit (w : C) (hw : G w) (j : TreeN) : G (ref w j) := by
    unfold ref r173RotationUnit
    rw [desired_norm U _ (fun _ => hw)]
    exact r173Rotation_one_unit

theorem ordinate_mul (i : Bool) (a b : C) : ordinate i (M a b)=a.1*ordinate i b+b.1*ordinate i a := by
    cases i
    · change -(a.2*b.1+a.1*b.2)=a.1*(-b.2)+b.1*(-a.2)
      rw [mul_neg,mul_neg,← neg_add,mul_comm a.2 b.1,add_comm]
    · change a.2*b.1+a.1*b.2=a.1*b.2+b.1*a.2
      rw [mul_comm a.2 b.1,add_comm]

theorem power_ordinate_bound (i : Bool) (w : C) (hw : G w) (g : F) (hg : 𝟘≤g) (hd : chord w≤g*g) (n : TreeN) :
        ordinate i (ref w n)≤num n*g := by
    induction n with
    | nil =>
      change ordinate i U≤num o*g
      have he : ordinate i U=𝟘 := by cases i; exact neg_zero; rfl
      rw [show (num o:F)=𝟘 from ofQ_zero,zero_mul,he]
      exact TreeR.le_refl _
    | cons h n ih =>
      cases h
      let a := ref w n
      let b := ref w (s n)
      have hn : D (csub b a)≤g*g := by rw [power_step_norm w hw n]; exact hd
      obtain ⟨_,_,h₃,h₄⟩ := coordinates_le (csub b a) g hg hn
      have hh : ordinate i b + -ordinate i a ≤ g := by
        cases i
        · change -b.2 + -(-a.2)≤g
          rw [neg_neg,add_comm]
          change -(b.2 + -a.2)≤g at h₄
          rwa [r87C_idNegSub] at h₄
        · exact h₃
      have he := real_le_add_of_sub_le hh
      rw [add_comm g (ordinate i a)] at he
      have ht := TreeR.le_trans he (TreeR.add_le_add_right g ih)
      change ordinate i b≤num (s n)*g
      rw [CNNA.HeldBudget.count_succ,right_distrib,one_mul,add_comm g]
      exact ht

theorem power_real_gap_bound (w : C) (hw : G w) (g : F) (hg : 𝟘≤g) (hd : chord w≤g*g) (n : TreeN) :
        𝟙 + -(ref w n).1 ≤ num n*g := by
    have h := power_real_bound w hw g hg hd n
    have hh := TreeR.add_le_add_right (-(ref w n).1) h
    rwa [add_assoc,add_comm (num n*g),← add_assoc,add_neg_cancel,zero_add] at hh

def linearDefect (i : Bool) (w : C) (n : TreeN) : F :=
    num n*ordinate i w + -ordinate i (ref w n)

theorem linear_defect_step (i : Bool) (w : C) (n : TreeN) :
        linearDefect i w (s n)=linearDefect i w n+
          (𝟙 + -w.1)*ordinate i (ref w n)+(𝟙 + -(ref w n).1)*ordinate i w := by
    unfold linearDefect
    rw [ref_step,ordinate_mul,CNNA.HeldBudget.count_succ]
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let T := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [num n,w.1,(ref w n).1,ordinate i w,ordinate i (ref w n)])
      (show polyCheck ((PE.one+A)*Y + -(B*T+X*Y))
        (A*Y + -T + (PE.one+ -B)*T+(PE.one+ -X)*Y)=true from by decide +kernel)

theorem linear_defect_bound (i : Bool) (w : C) (hw : G w) (g : F) (hg : 𝟘≤g) (hd : chord w≤g*g)
        (hy : 𝟘≤ordinate i w) (n : TreeN) (hs : ∀ j, L j n → 𝟘≤ordinate i (ref w j)) :
        𝟘≤linearDefect i w n ∧ linearDefect i w n≤(num n*g)*(num n*g) := by
    induction n with
    | nil =>
      have he : ordinate i U=𝟘 := by cases i <;> change _=𝟘; exact neg_zero; rfl
      change 𝟘≤num o*ordinate i w+ -ordinate i U ∧ (num o*ordinate i w+ -ordinate i U)≤(num o*g)*(num o*g)
      rw [show (num o:F)=𝟘 from ofQ_zero,zero_mul,zero_mul,he,neg_zero,add_zero,zero_mul]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons d n ih =>
      cases d
      have hh := ih (fun j hj => hs j (TreeN.le_trans hj (TreeN.le_succ n)))
      have hp := hs n (TreeN.le_succ n)
      have ha := one_sub_re_nonneg w hw
      have hb := one_sub_re_nonneg (ref w n) (power_unit w hw n)
      change 𝟘≤linearDefect i w (s n) ∧ linearDefect i w (s n)≤(num (s n)*g)*(num (s n)*g)
      rw [linear_defect_step]
      constructor
      · exact c109_add_nonneg (c109_add_nonneg hh.1 (c109_mul_nonneg ha hp)) (c109_mul_nonneg hb hy)
      · have hga := power_real_gap_bound w hw g hg hd (s o)
        change 𝟙 + -(ref w TreeN.one).1≤num TreeN.one*g at hga
        rw [show ref w TreeN.one=w from ref_one w,TreeR.natR_one,one_mul] at hga
        have hgb := power_real_gap_bound w hw g hg hd n
        have hy' := power_ordinate_bound i w hw g hg hd (s o)
        change ordinate i (ref w TreeN.one)≤num TreeN.one*g at hy'
        rw [show ref w TreeN.one=w from ref_one w,TreeR.natR_one,one_mul] at hy'
        have hp' := power_ordinate_bound i w hw g hg hd n
        have h1 := TreeR.mul_le_mul_of_nonneg_left hp hga
        rw [mul_comm (ordinate i (ref w n)),mul_comm (ordinate i (ref w n)) g] at h1
        have h2 := TreeR.mul_le_mul_of_nonneg_left hg hp'
        have h3 := TreeR.mul_le_mul_of_nonneg_left hy hgb
        rw [mul_comm (ordinate i w),mul_comm (ordinate i w)] at h3
        have h4 := TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg (CNNA.D2Radian.num_nonneg n) hg) hy'
        have h := TreeR.add_le_add (TreeR.add_le_add hh.2 (TreeR.le_trans h1 h2)) (TreeR.le_trans h3 h4)
        rw [CNNA.HeldBudget.count_succ]
        let X := PE.var o
        let Y := PE.var (s o)
        have he : ((𝟙+num n)*g)*((𝟙+num n)*g)=
             (num n*g)*(num n*g)+g*(num n*g)+(num n*g)*g+g*g :=
          polyCheck_sound (lookup [num n,g]) (show polyCheck
            (((PE.one+X)*Y)*((PE.one+X)*Y)) ((X*Y)*(X*Y)+Y*(X*Y)+(X*Y)*Y+Y*Y)=true from by decide +kernel)
        rw [he]
        have h5 := TreeR.add_le_add_left ((num n*g)*(num n*g)+g*(num n*g)+(num n*g)*g) (c109_mul_self_nonneg g)
        rw [add_zero] at h5
        exact TreeR.le_trans h h5

end CNNA.D2RadianPower
