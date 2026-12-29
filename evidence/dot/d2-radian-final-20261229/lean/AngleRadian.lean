import AngleLimit
import Phase3_0271.D3RealAngleModulus

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.PaperFNativeSampling LocalStar.SComplex
namespace CNNA.D2Radian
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

def ordinate (i : Bool) (z : C) : F := if i then z.2 else -z.2
theorem ordinate_ground (i : Bool) (z : C) : ordinate i z=gd i z (s o) := by
    unfold ordinate D2AngleGlobal.ground
    rw [ref_one]
theorem ordinate_sq (i : Bool) (z : C) : ordinate i z*ordinate i z=z.2*z.2 := by
    cases i <;> change _=z.2*z.2
    · exact neg_mul_neg _ _
    · rfl
theorem ordinate_double (i : Bool) (z : C) : ordinate i (M z z)=two*z.1*ordinate i z := by
    cases i
    · change -(z.2*z.1+z.1*z.2)=two*z.1*(-z.2)
      unfold D2AngleRefinement.two
      rw [mul_comm z.2 z.1, right_distrib,one_mul,right_distrib,mul_neg,← neg_add]
    · change z.2*z.1+z.1*z.2=two*z.1*z.2
      unfold D2AngleRefinement.two
      rw [mul_comm z.2 z.1,right_distrib,one_mul,right_distrib]

theorem num_nonneg (n : TreeN) : 𝟘≤num n := CNNA.PaperECompletion.num_nonneg n
theorem count_next (k : TreeN) : num (count (s k))=two*num (count k) := by
    change num (count k+count k)=two*num (count k)
    rw [TreeR.natR_add]
    unfold D2AngleRefinement.two
    rw [right_distrib,one_mul]

theorem count_chord_bound (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        num (count k)*chord (rootAt i z k) ≤ four := by
    induction k with
    | nil =>
      change num TreeN.one*chord z≤four
      rw [TreeR.natR_one,one_mul]
      have h := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg i z o) (gap_zero_le i z hz)
      have hh := TreeR.mul_le_mul_of_nonneg_left two_nonneg (gap_zero_le i z hz)
      rw [mul_comm (gap i z o) two,gap_sq] at h
      have he : two*two=four := by unfold D2AngleRefinement.four; change two*(𝟙+𝟙)=two+two; rw [left_distrib,mul_one]
      rw [he] at hh
      exact TreeR.le_trans h hh
    | cons h k ih =>
      cases h
      change num (count (s k))*chord (rootAt i z (s k))≤four
      rw [count_next]
      have h := TreeR.mul_le_mul_of_nonneg_left
        (c109_mul_nonneg two_nonneg (num_nonneg (count k))) (gap_chord_step i z k hz hs)
      have he : (two*num (count k))*(halfR*chord (rootAt i z k))=
          num (count k)*chord (rootAt i z k) := by
        rw [mul_mul_mul_comm,mul_comm two halfR,half_two,one_mul]
      rw [he] at h
      exact TreeR.le_trans h ih

def scaled (i : Bool) (z : C) (k : TreeN) : F :=
    num (count k)*ordinate i (rootAt i z k)

theorem scaled_step (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        scaled i z (s k) + -scaled i z k =
          (num (count (s k))*(𝟙 + -(rootAt i z (s k)).1))*ordinate i (rootAt i z (s k)) := by
    let w := rootAt i z (s k)
    have h := rootAt_spec i z hz hs k
    have he : M w w=rootAt i z k := (half_square i _ h.1 h.2.1).2
    have hh := ordinate_double i w
    rw [he] at hh
    unfold scaled
    rw [count_next,hh]
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let T := PE.one+PE.one
    change (two*num (count k))*ordinate i w + -(num (count k)*(two*w.1*ordinate i w)) =
       ((two*num (count k))*(𝟙 + -w.1))*ordinate i w
    exact polyCheck_sound (lookup [num (count k),w.1,ordinate i w]) (show polyCheck
      ((T*A)*X + -(A*(T*B*X))) (((T*A)*(PE.one+ -B))*X) = true from by decide +kernel)

theorem ordinate_nonneg (i : Bool) (z : C) (k : TreeN) (hz : G z) (hs : 𝟘≤gd i z (s o)) :
        𝟘≤ordinate i (rootAt i z k) := by
    rw [ordinate_ground]
    exact (rootAt_spec i z hz hs k).2.1

theorem ordinate_le_gap (i : Bool) (z : C) (k : TreeN) :
        ordinate i (rootAt i z k)≤gap i z k := by
    let w := rootAt i z k
    apply r67C_le_of_sq_le _ _ (gap_nonneg i z k)
    rw [ordinate_sq,gap_sq]
    have h := c109_mul_self_nonneg (𝟙 + -w.1)
    have h' := TreeR.add_le_add_right ((-w.2)*(-w.2)) h
    rw [zero_add,neg_mul_neg] at h'
    change w.2*w.2≤(𝟙 + -w.1)*(𝟙 + -w.1)+(𝟘 + -w.2)*(𝟘 + -w.2)
    rwa [zero_add,neg_mul_neg]

theorem scaled_nonneg (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        𝟘≤scaled i z k := c109_mul_nonneg (num_nonneg _) (ordinate_nonneg i z k hz hs)

theorem one_sub_re_nonneg (w : C) (hw : G w) : 𝟘≤(𝟙 + -w.1) :=
    by
      have h := TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg (CNNA.PaperFNativeSampling.unit_coord_bounds w hw).1)
      rwa [add_neg_cancel] at h

theorem chord_factor (w : C) (hw : G w) : chord w=two*(𝟙 + -w.1) := by
    rw [chord_linear w hw]
    change two + -(two*w.1)=two*(𝟙 + -w.1)
    rw [left_distrib,mul_one,mul_neg]

theorem scaled_inc_bound (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        𝟘≤scaled i z (s k) + -scaled i z k ∧
        scaled i z (s k) + -scaled i z k≤two*gap i z (s k) := by
    let w := rootAt i z (s k)
    have hw := (rootAt_spec i z hz hs (s k)).1
    have hg : 𝟘≤(𝟙 + -w.1) := one_sub_re_nonneg w hw
    have hn := num_nonneg (count (s k))
    have ho := ordinate_nonneg i z (s k) hz hs
    have hng := c109_mul_nonneg hn hg
    rw [scaled_step i z hz hs k]
    constructor
    · exact c109_mul_nonneg hng ho
    · have h := count_chord_bound i z hz hs (s k)
      rw [chord_factor w hw] at h
      have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt half_pos) h
      have he : halfR*(num (count (s k))*(two*(𝟙 + -w.1)))=
          num (count (s k))*(𝟙 + -w.1) := by
        rw [← mul_assoc, mul_comm halfR (num (count (s k))),mul_assoc,← mul_assoc halfR,half_two,one_mul]
      have hfour : halfR*four=two := by unfold D2AngleRefinement.four; rw [left_distrib,half_two]; rfl
      rw [he,hfour] at hh
      have h1 := TreeR.mul_le_mul_of_nonneg_left ho hh
      rw [mul_comm (ordinate i w) _,mul_comm (ordinate i w) two] at h1
      exact TreeR.le_trans h1 (TreeR.mul_le_mul_of_nonneg_left two_nonneg (ordinate_le_gap i z (s k)))

def tailBudget (i : Bool) (z : C) (k : TreeN) : F :=
    two*budget i z k

theorem tailBudget_nonneg (i : Bool) (z : C) (k : TreeN) : 𝟘≤tailBudget i z k :=
    c109_mul_nonneg two_nonneg (budget_nonneg i z k)

theorem tailBudget_step (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        two*gap i z (s k)≤tailBudget i z k + -tailBudget i z (s k) := by
    have h := TreeR.mul_le_mul_of_nonneg_left two_nonneg (budget_step i z k hz hs)
    rwa [left_distrib,mul_neg] at h

theorem scaled_mono_step (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        scaled i z k≤scaled i z (s k) := by
    have h := TreeR.add_le_add_right (scaled i z k) (scaled_inc_bound i z hz hs k).1
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

theorem scaled_tail_step (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k : TreeN) :
        scaled i z (s k)≤scaled i z k+(tailBudget i z k + -tailBudget i z (s k)) := by
    have h := real_le_add_of_sub_le (TreeR.le_trans (scaled_inc_bound i z hz hs k).2 (tailBudget_step i z hz hs k))
    rwa [add_comm] at h

theorem scaled_tail (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) (k d : TreeN) :
        scaled i z k≤scaled i z (k+d) ∧
        scaled i z (k+d)≤scaled i z k+(tailBudget i z k + -tailBudget i z (k+d)) := by
    induction d with
    | nil =>
      change scaled i z k≤scaled i z (k+o) ∧ scaled i z (k+o)≤scaled i z k+(tailBudget i z k + -tailBudget i z (k+o))
      rw [TreeN.add_zero,add_neg_cancel,add_zero]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons h d ih =>
      cases h
      change scaled i z k≤scaled i z (k+s d) ∧ scaled i z (k+s d)≤scaled i z k+(tailBudget i z k + -tailBudget i z (k+s d))
      rw [TreeN.add_succ]
      refine ⟨TreeR.le_trans ih.1 (scaled_mono_step i z hz hs _),?_⟩
      have hh := TreeR.le_trans (scaled_tail_step i z hz hs (k+d))
        (TreeR.add_le_add_right (tailBudget i z (k+d) + -tailBudget i z (s (k+d))) ih.2)
      rwa [add_assoc,add_assoc (tailBudget i z k),← add_assoc (-tailBudget i z (k+d)),neg_add_cancel,zero_add] at hh

theorem tailBudget_small (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o)) {k j : TreeN}
        (h : L (D2AngleRefinement.modulus (s k)) j) : tailBudget i z j≤ofQ (eps (K := QStar) k) := by
    have hb := TreeR.mul_le_mul_of_nonneg_left two_nonneg (budget_small i z hz hs h)
    rwa [eps_double] at hb

theorem scaled_cauchy (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤gd i z (s o))
        (k a b : TreeN) (ha : L (D2AngleRefinement.modulus (s k)) a) (hb : L (D2AngleRefinement.modulus (s k)) b) :
        scaled i z a≤scaled i z b+ofQ (eps (K := QStar) k) := by
    cases TreeN.le_or_lt a b with
    | inl h =>
      obtain ⟨d,rfl⟩ := TreeN.exists_of_le h
      have hh := TreeR.add_le_add_left (scaled i z (a+d)) (ofQ_le_ofQ (eps_nonneg k))
      rw [ofQ_zero,add_zero] at hh
      exact TreeR.le_trans (scaled_tail i z hz hs a d).1 hh
    | inr h =>
      obtain ⟨d,rfl⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
      have ht := (scaled_tail i z hz hs b d).2
      have hp := TreeR.neg_le_neg (tailBudget_nonneg i z (b+d))
      rw [neg_zero] at hp
      have h₁ := TreeR.add_le_add_left (tailBudget i z b) hp
      rw [add_zero] at h₁
      exact TreeR.le_trans ht (TreeR.add_le_add_left _ (TreeR.le_trans h₁ (tailBudget_small i z hz hs hb)))

def ordinateName (i : Bool) (z : N) : CSeq QStar := if i then z.2 else negSeq z.2
theorem ordinate_name (i : Bool) (z : N) : mkR (ordinateName i z)=ordinate i (value z) := by
    cases i
    · rfl
    · rfl

def scaledName (i : Bool) (z : N) (k : TreeN) : CSeq QStar :=
    mulSeq (constSeq (natCast (count k))) (ordinateName i (rootName i z k))

theorem scaled_name (i : Bool) (z : N) (k : TreeN) : mkR (scaledName i z k)=scaled i (value z) k := by
    rw [scaledName,← mul_mk,ordinate_name,root_name]
    rfl

def radianTower (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        TrackedCauchyTower QStar where
    r k := scaledName i z k
    ν k := D2AngleRefinement.modulus (s k)
    cauchy := by
      intro k a b ha hb
      rw [scaled_name,scaled_name]
      exact scaled_cauchy i (value z) hz hs k a b ha hb

def radians (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) : F :=
    (radianTower i z hz hs).limit

theorem radians_converges (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (scaled i (value z)) (radians i z hz hs) := by
    have h := (radianTower i z hz hs).tower_converges
    have e : (fun k => mkR ((radianTower i z hz hs).r k)) = scaled i (value z) := by
      funext k
      exact scaled_name i z k
    rw [e] at h
    exact h

end CNNA.D2Radian
