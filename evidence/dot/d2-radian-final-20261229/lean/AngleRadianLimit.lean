import AngleRadianPower
import Phase3_0271.LagCesaro

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.PaperFNativeSampling LocalStar.SComplex
namespace CNNA.D2RadianLimit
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

def cap : F := 𝟙+two*(four*two)
def B : F := two*cap

theorem cap_nonneg : 𝟘≤cap :=
    c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one)
      (c109_mul_nonneg two_nonneg (c109_mul_nonneg four_nonneg two_nonneg))

theorem B_nonneg : 𝟘≤B := c109_mul_nonneg two_nonneg cap_nonneg

theorem count_le {m n : TreeN} (h : L m n) : num m≤num n :=
    ofQ_le_ofQ (TOField.natCast_le h)

theorem count_positive {n : TreeN} (h : P o n) : 𝟘<num n := by
    change ofQ (𝟘:QStar)<ofQ (natCast n)
    exact ofQ_lt_ofQ (TOField.natCast_lt h)

theorem ordinate_le_one (i : Bool) (z : C) (hz : G z) : ordinate i z≤𝟙 := by
    cases i
    · exact (unit_coord_bounds z hz).2.2.2
    · exact (unit_coord_bounds z hz).2.2.1

theorem scaled_zero (i : Bool) (z : C) : scaled i z o = ordinate i z := by
    change num TreeN.one*ordinate i z=ordinate i z
    rw [TreeR.natR_one,one_mul]

theorem scaled_cap (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        scaled i z k≤cap := by
    have ha := (scaled_tail i z hz hs o k).2
    rw [TreeN.zero_add,scaled_zero] at ha
    have hb := TreeR.neg_le_neg (tailBudget_nonneg i z k)
    rw [neg_zero] at hb
    have hc := TreeR.add_le_add_left (tailBudget i z o) hb
    rw [add_zero] at hc
    have hd := TreeR.mul_le_mul_of_nonneg_left four_nonneg (gap_zero_le i z hz)
    have he := TreeR.mul_le_mul_of_nonneg_left two_nonneg hd
    exact TreeR.le_trans ha (TreeR.add_le_add (ordinate_le_one i z hz) (TreeR.le_trans hc he))

theorem gap_le_ordinate (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) (hk : P o k) :
        gap i z k≤two*ordinate i (rootAt i z k) := by
    let w := rootAt i z k
    have hw := (rootAt_spec i z hz hs k).1
    have hre : 𝟘≤w.1 := by
      cases k with
      | nil => exact False.elim (TreeN.lt_irrefl _ hk)
      | cons h j => cases h; exact half_re_nonneg i (rootAt i z j)
    have h := chord_le_ground i w hw hre
    rw [← ordinate_ground] at h
    apply r67C_le_of_sq_le _ _ (c109_mul_nonneg two_nonneg (ordinate_nonneg i z k hz hs))
    rw [gap_sq]
    have he : two*ordinate i w=ordinate i w+ordinate i w := by unfold D2AngleRefinement.two; rw [right_distrib,one_mul]
    rw [he]
    exact h

theorem scaled_gap_cap (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) (hk : P o k) :
        num (count k)*gap i z k≤B := by
    have h := TreeR.mul_le_mul_of_nonneg_left (CNNA.D2Radian.num_nonneg (count k)) (gap_le_ordinate i z hz hs k hk)
    rw [← mul_assoc,mul_comm (num (count k)) two,mul_assoc] at h
    exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left two_nonneg (scaled_cap i z hz hs k))

theorem dyadic_ordinate_nonneg (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k j : TreeN)
        (hj : L j (count k)) : 𝟘≤ordinate i (ref (rootAt i z k) j) := by
    apply TreeR.le_of_not_lt
    intro ht
    have hn : ¬z.1<𝟙 := by
      intro hr
      have hh := dyadic_ground_nonneg i z hz hr hs k j hj
      unfold D2AngleGlobal.ground at hh
      exact TreeR.not_lt_of_le hh ht
    have he := unit_real_one z hz (TreeR.le_antisymm (unit_coord_bounds _ hz).1 (TreeR.le_of_not_lt hn))
    rw [he,root_at_one,ref_one_all] at ht
    have hU : ordinate i U=𝟘 := by cases i; exact neg_zero; rfl
    rw [hU] at ht
    exact TreeR.lt_irrefl _ ht

def stageDefect (i : Bool) (z : C) (n k : TreeN) : F :=
    scaled i z k + -(num n*ordinate i (approxRoot i z n k))

theorem divider_count (n k : TreeN) (hn : P o n) :
        num (count k)=num n*num (divider n k).1+num (divider n k).2 := by
    rw [← (divider_spec n hn k).1,TreeR.natR_add,TreeR.natR_mul,mul_comm (num (divider n k).1)]

theorem stage_defect_split (i : Bool) (z : C) (n k : TreeN) (hn : P o n) :
        stageDefect i z n k =
          num (divider n k).2*ordinate i (rootAt i z k)+
            num n*linearDefect i (rootAt i z k) (divider n k).1 := by
    unfold stageDefect scaled linearDefect approxRoot
    rw [divider_count n k hn]
    let A := PE.var o
    let B := PE.var (s o)
    let R := PE.var (s (s o))
    let X := PE.var (s (s (s o)))
    let Y := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [num n,num (divider n k).1,num (divider n k).2,ordinate i (rootAt i z k),ordinate i (ref (rootAt i z k) (divider n k).1)])
      (show polyCheck ((A*B+R)*X + -(A*Y)) (R*X + A*(B*X + -Y))=true from by decide +kernel)

theorem stage_defect_bound (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (n k : TreeN)
        (hn : P o n) (hk : P o k) :
        𝟘≤stageDefect i z n k ∧
        num n*stageDefect i z n k≤B*B+(num n*num n)*ordinate i (rootAt i z k) := by
    let w := rootAt i z k
    let m := (divider n k).1
    let r := (divider n k).2
    let g := gap i z k
    let y := ordinate i w
    have hy : 𝟘≤y := ordinate_nonneg i z k hz hs
    have hg : 𝟘≤g := gap_nonneg i z k
    have hw := (rootAt_spec i z hz hs k).1
    have hn0 := CNNA.D2Radian.num_nonneg n
    have hm : L (m*n) (count k) := by
      have h := TreeN.le_add (m*n) r
      rwa [(divider_spec n hn k).1] at h
    have hm' : L m (count k) := by
      have h := TreeN.mul_le_mul_left m (TreeN.succ_le_of_lt hn)
      change L (m*TreeN.one) (m*n) at h
      rw [TreeN.mul_one] at h
      exact TreeN.le_trans h hm
    have hh := linear_defect_bound i w hw g hg
      (by rw [gap_sq]; exact TreeR.le_refl _) hy m
      (fun j hj => dyadic_ordinate_nonneg i z hz hs k j (TreeN.le_trans hj hm'))
    rw [stage_defect_split i z n k hn]
    constructor
    · exact c109_add_nonneg (c109_mul_nonneg (CNNA.D2Radian.num_nonneg r) hy) (c109_mul_nonneg hn0 hh.1)
    · have hmn := count_le hm
      rw [TreeR.natR_mul,mul_comm (num m)] at hmn
      have hmg := TreeR.mul_le_mul_of_nonneg_left hg hmn
      rw [mul_comm g (num n*num m),mul_comm g (num (count k))] at hmg
      have hcap := TreeR.le_trans hmg (scaled_gap_cap i z hz hs k hk)
      have hcap0 := c109_mul_nonneg (c109_mul_nonneg hn0 (CNNA.D2Radian.num_nonneg m)) hg
      have hcap1 := TreeR.mul_le_mul_of_nonneg_left hcap0 hcap
      rw [mul_comm ((num n*num m)*g) B] at hcap1
      have hcap2 := TreeR.mul_le_mul_of_nonneg_left B_nonneg hcap
      have hcap' := TreeR.le_trans hcap1 hcap2
      have hd := TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg hn0 hn0) hh.2
      have he : (num n*num n)*((num m*g)*(num m*g))=((num n*num m)*g)*((num n*num m)*g) := by
        let X := PE.var o
        let Y := PE.var (s o)
        let Z := PE.var (s (s o))
        exact polyCheck_sound (lookup [num n,num m,g]) (show polyCheck
          ((X*X)*((Y*Z)*(Y*Z))) (((X*Y)*Z)*((X*Y)*Z))=true from by decide +kernel)
      rw [he] at hd
      have hD := TreeR.le_trans hd hcap'
      have hr := count_le (TreeN.le_of_lt (divider_spec n hn k).2)
      have hR := TreeR.mul_le_mul_of_nonneg_left hy hr
      rw [mul_comm y (num r),mul_comm y (num n)] at hR
      have hR' := TreeR.mul_le_mul_of_nonneg_left hn0 hR
      rw [← mul_assoc,← mul_assoc] at hR'
      change num n*(num r*y+num n*linearDefect i w m)≤B*B+(num n*num n)*y
      rw [left_distrib,← mul_assoc,← mul_assoc,add_comm]
      exact TreeR.add_le_add hD hR' 

theorem ordinate_conv (i : Bool) {f : TreeN → C} {a : C} (h : CConverges f a) :
        ConvergesTo (fun k => ordinate i (f k)) (ordinate i a) := by
    cases i
    · exact TreeR.converges_neg h.2
    · exact h.2

theorem limit_defect (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) (n : TreeN) :
        ConvergesTo (stageDefect i (value z) n)
          (radians i z hz hs + -(num n*ordinate i (rootLimit i z n hz hs))) :=
    TreeR.converges_add (radians_converges i z hz hs)
      (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant _) (ordinate_conv i (root_limit_converges i z n hz hs))))

theorem root_ordinate_converges (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) :
        ConvergesTo (fun k => ordinate i (rootAt i z k)) 𝟘 := by
    have hh := ordinate_conv i (root_at_converges i z hz hs)
    have hU : ordinate i U=𝟘 := by cases i; exact neg_zero; rfl
    rwa [hU] at hh

def minDefect (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) (n : TreeN) : F :=
    radians i z hz hs + -(num n*ordinate i (rootLimit i z n hz hs))

theorem min_defect_bound (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) (n : TreeN) (hn : P o n) :
        𝟘≤minDefect i z hz hs n ∧ num n*minDefect i z hz hs n≤B*B := by
    have h := limit_defect i z hz hs n
    constructor
    · apply omegaConverges_ge_of_eventual_bound _ _ _ h (s o)
      intro k hk
      exact (stage_defect_bound i (value z) hz hs n k hn (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hk)).1
    · let f := fun k => B*B+(num n*num n)*ordinate i (rootAt i (value z) k)+ -(num n*stageDefect i (value z) n k)
      have hc : ConvergesTo f (B*B+(num n*num n)*𝟘 + -(num n*minDefect i z hz hs n)) :=
        TreeR.converges_add (TreeR.converges_add (omegaRealConverges_constant _)
          (TreeR.converges_mul (omegaRealConverges_constant _) (root_ordinate_converges i (value z) hz hs)))
          (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant _) h))
      rw [mul_zero,add_zero] at hc
      have hh := omegaConverges_ge_of_eventual_bound _ _ _ hc (s o) (fun k hk =>
        by
          have hb := (stage_defect_bound i (value z) hz hs n k hn (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hk)).2
          have ht := TreeR.add_le_add_right (-(num n*stageDefect i (value z) n k)) hb
          rwa [add_neg_cancel] at ht)
      have ht := TreeR.add_le_add_right (num n*minDefect i z hz hs n) hh
      rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at ht

theorem mul_le_reflect {x y a : F} (ha : 𝟘<a) (h : a*x≤a*y) : x≤y :=
    TreeR.le_of_not_lt (fun hn => TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left ha hn))

theorem scaled_root_converges (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (fun n => num n*ordinate i (rootLimit i z n hz hs)) (radians i z hz hs) := by
    intro k
    have he : 𝟘<ofQ (eps (K := QStar) k) := by rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨A,hA⟩ := CNNA.PaperELag.absorb he (B*B)
    let T := TreeN.maxN A (s o)
    refine ⟨T,fun n h => ?_⟩
    have hn : P o n := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _)
      (TreeN.le_trans (TreeN.le_maxN_right _ _) h)
    have hh := min_defect_bound i z hz hs n hn
    have hL := mul_le_reflect (count_positive hn)
      (TreeR.le_trans hh.2 (hA n (TreeN.le_trans (TreeN.le_maxN_left _ _) h)))
    unfold minDefect at hh hL
    have hU := TreeR.add_le_add_right (num n*ordinate i (rootLimit i z n hz hs)) hh.1
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hU
    have hV := real_le_add_of_sub_le hL
    rw [add_comm (ofQ (eps k))] at hV
    exact ⟨TreeR.le_trans hU (by
       have hE := TreeR.add_le_add_left (radians i z hz hs) (TreeR.le_of_lt he)
       rwa [add_zero] at hE),hV⟩

theorem stage_real_gap (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (n k : TreeN)
        (hn : P o n) (hk : P o k) : num n*(𝟙 + -(approxRoot i z n k).1)≤B := by
    let w := rootAt i z k
    let m := (divider n k).1
    let g := gap i z k
    have hg : 𝟘≤g := gap_nonneg i z k
    have hw := (rootAt_spec i z hz hs k).1
    have he := power_real_gap_bound w hw g hg (by rw [gap_sq]; exact TreeR.le_refl _) m
    have hh := TreeR.mul_le_mul_of_nonneg_left (CNNA.D2Radian.num_nonneg n) he
    rw [← mul_assoc] at hh
    have hm : L (m*n) (count k) := by
      have h := TreeN.le_add (m*n) (divider n k).2
      rwa [(divider_spec n hn k).1] at h
    have hmn := count_le hm
    rw [TreeR.natR_mul,mul_comm (num m)] at hmn
    have hmg := TreeR.mul_le_mul_of_nonneg_left hg hmn
    rw [mul_comm g (num n*num m),mul_comm g (num (count k))] at hmg
    exact TreeR.le_trans hh (TreeR.le_trans hmg (scaled_gap_cap i z hz hs k hk))

theorem root_real_gap (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o))
        (n : TreeN) (hn : P o n) : num n*(𝟙 + -(rootLimit i z n hz hs).1)≤B := by
    have h := TreeR.converges_mul (omegaRealConverges_constant (num n))
      (TreeR.converges_add (omegaRealConverges_constant (𝟙:F))
        (TreeR.converges_neg (root_limit_converges i z n hz hs).1))
    exact omegaConverges_le_of_eventual_bound _ _ _ h (s o)
      (fun k hk => stage_real_gap i (value z) hz hs n k hn (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hk))

theorem root_real_converges (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (fun n => (rootLimit i z n hz hs).1) 𝟙 := by
    intro k
    have he : 𝟘<ofQ (eps (K := QStar) k) := by rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨A,hA⟩ := CNNA.PaperELag.absorb he B
    let T := TreeN.maxN A (s o)
    refine ⟨T,fun n h => ?_⟩
    have hn : P o n := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _)
      (TreeN.le_trans (TreeN.le_maxN_right _ _) h)
    have hL := mul_le_reflect (count_positive hn)
      (TreeR.le_trans (root_real_gap i z hz hs n hn) (hA n (TreeN.le_trans (TreeN.le_maxN_left _ _) h)))
    have hV := real_le_add_of_sub_le hL
    rw [add_comm (ofQ (eps k))] at hV
    have hU := (unit_coord_bounds _ (root_limit_unit i z n hz hs)).1
    exact ⟨TreeR.le_trans hU (by
       have hE := TreeR.add_le_add_left (𝟙:F) (TreeR.le_of_lt he)
       rwa [add_zero] at hE),hV⟩

def signedRadians (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) : F :=
    if i then radians i z hz hs else -(radians i z hz hs)

theorem signed_scaled_root_converges (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (fun n => num n*(rootLimit i z n hz hs).2) (signedRadians i z hz hs) := by
    have h := scaled_root_converges i z hz hs
    cases i
    · have h' := TreeR.converges_neg h
      change ConvergesTo (fun n => -(num n*(-(rootLimit false z n hz hs).2))) _ at h'
      have he : (fun n => -(num n*(-(rootLimit false z n hz hs).2))) =
        (fun n => num n*(rootLimit false z n hz hs).2) := by
        funext n
        rw [mul_neg,neg_neg]
      rw [he] at h'
      exact h'
    · exact h

end CNNA.D2RadianLimit
