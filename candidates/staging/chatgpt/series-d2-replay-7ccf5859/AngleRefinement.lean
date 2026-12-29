import AngleNames

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.PaperFNativeSampling LocalStar.SComplex

namespace CNNA.D2AngleRefinement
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

def divider (n : TreeN) : TreeN → TreeN × TreeN
    | [] => if L n (s o) then (s o,o) else (o,s o)
    | _::k =>
      let e := divider n k
      let m := e.1+e.1
      let r := e.2+e.2
      if L n r then (s m,TreeN.diff n r) else (m,r)

theorem divider_spec (n : TreeN) (hn : P o n) (k : TreeN) :
        (divider n k).1*n + (divider n k).2 = count k ∧ P (divider n k).2 n := by
    induction k with
    | nil =>
      change (if L n (s o) then (s o,o) else (o,s o)).1*n +
        (if L n (s o) then (s o,o) else (o,s o)).2 = s o ∧
          P (if L n (s o) then (s o,o) else (o,s o)).2 n
      split
      · next h =>
        have he : n=s o := TreeN.le_antisymm h (TreeN.succ_le_of_lt hn)
        rw [he]
        exact ⟨rfl,TreeN.zero_lt_succ _⟩
      · next h =>
        refine ⟨rfl,?_⟩
        exact (TreeN.le_or_lt _ _).resolve_left h
    | cons h k ih =>
      cases h
      let m := (divider n k).1
      let r := (divider n k).2
      have he : m*n+r=count k := ih.1
      have hr : P r n := ih.2
      have hrr : P (r+r) (n+n) := TreeN.lt_trans (TreeN.add_lt_add_left r hr) (TreeN.add_lt_add_right n hr)
      change (if L n (r+r) then (s (m+m),TreeN.diff n (r+r)) else (m+m,r+r)).1*n +
        (if L n (r+r) then (s (m+m),TreeN.diff n (r+r)) else (m+m,r+r)).2 = count k+count k ∧
          P (if L n (r+r) then (s (m+m),TreeN.diff n (r+r)) else (m+m,r+r)).2 n
      split
      · next h =>
        constructor
        · change s (m+m)*n+TreeN.diff n (r+r)=count k+count k
          rw [TreeN.succ_mul,TreeN.add_comm n ((m+m)*n),TreeN.add_assoc,TreeN.add_diff h,
             right_distrib,add_add_add_comm,he]
        · change P (TreeN.diff n (r+r)) n
          rw [← TreeN.add_diff h] at hrr
          exact TreeN.lt_of_add_lt_add_left hrr
      · next h =>
        constructor
        · change (m+m)*n+(r+r)=count k+count k
          rw [right_distrib,add_add_add_comm,he]
        · exact (TreeN.le_or_lt _ _).resolve_left h

theorem quotient_step (n k : TreeN) :
        (divider n (s k)).1=(divider n k).1+(divider n k).1 ∨
        (divider n (s k)).1=s ((divider n k).1+(divider n k).1) := by
    rw [show divider n (s k) = (if L n ((divider n k).2+(divider n k).2) then
        (s ((divider n k).1+(divider n k).1),TreeN.diff n ((divider n k).2+(divider n k).2))
        else ((divider n k).1+(divider n k).1,(divider n k).2+(divider n k).2)) from rfl]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

def approxRoot (i : Bool) (z : C) (n k : TreeN) : C := ref (rootAt i z k) (divider n k).1

def approxRootName (i : Bool) (z : N) (n k : TreeN) : N := powerName (rootName i z k) (divider n k).1

theorem approx_root_name (i : Bool) (z : N) (n k : TreeN) : value (approxRootName i z n k)=approxRoot i (value z) n k := by
    exact root_power_name i z k (divider n k).1

theorem approx_unit (i : Bool) (z : C) (n k : TreeN) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) :
        G (approxRoot i z n k) := by
    unfold approxRoot ref r173RotationUnit
    rw [desired_norm U _ (fun _ => (rootAt_spec i z hz hs k).1)]
    exact r173Rotation_one_unit

theorem approx_step (i : Bool) (z : C) (n k : TreeN) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) :
        approxRoot i z n (s k)=approxRoot i z n k ∨
        approxRoot i z n (s k)=M (rootAt i z (s k)) (approxRoot i z n k) := by
    let w := rootAt i z (s k)
    let t := rootAt i z k
    have h := rootAt_spec i z hz hs k
    have he : M w w=t := (half_square i t h.1 h.2.1).2
    rcases quotient_step n k with he'|he'
    · apply Or.inl
      unfold approxRoot
      rw [he']
      exact half_ref_double t w he _
    · apply Or.inr
      unfold approxRoot
      rw [he',ref_step,half_ref_double t w he]

def two : F := 𝟙+𝟙
def four : F := two+two
def halfR : F := ofQ (eps (K := QStar) TreeN.one)
def quarterR : F := ofQ (eps (K := QStar) (s TreeN.one))
def threeQuarterR : F := ofQ (eps (K := QStar) TreeN.one + eps (s TreeN.one))

theorem two_nonneg : 𝟘≤two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
theorem half_pos : 𝟘<halfR := by unfold halfR; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
theorem quarter_pos : 𝟘<quarterR := by unfold quarterR; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
theorem three_quarter_nonneg : 𝟘≤threeQuarterR := by
    unfold threeQuarterR
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (by decide +kernel)
theorem half_two : halfR*two=𝟙 := by
    unfold halfR two
    rw [← ofQ_one,← ofQ_add,← ofQ_mul]
    apply congrArg ofQ
    rw [left_distrib,mul_one]
    change eps (K := QStar) (s o) + eps (s o) = 𝟙
    rw [eps_succ_add,eps_zero]
theorem quarter_two : quarterR*two=halfR := by
    unfold quarterR halfR two
    rw [← ofQ_one,← ofQ_add,← ofQ_mul]
    apply congrArg ofQ
    rw [left_distrib,mul_one,eps_succ_add]
theorem half_sq : halfR*halfR=quarterR := by
    unfold halfR quarterR
    rw [← ofQ_mul]
    apply congrArg ofQ
    rw [← eps_add]
    rfl
theorem half_le_three_quarter_sq : halfR ≤ threeQuarterR*threeQuarterR := by
    unfold halfR threeQuarterR
    rw [← ofQ_mul]
    exact ofQ_le_ofQ (by decide +kernel)

theorem chord_square (w : C) (hw : G w) : chord (M w w)=(two*(𝟙+w.1))*chord w := by
    rw [chord_linear _ (r173Rotation_mul_unit w w hw hw),chord_linear w hw]
    let A := PE.var o
    let B := PE.var (s o)
    let T := PE.one+PE.one
    have he : (𝟙+𝟙) + -((𝟙+𝟙)*(M w w).1) =
        (two*(𝟙+w.1))*((𝟙+𝟙) + -((𝟙+𝟙)*w.1)) + two*(D w + -𝟙) :=
      polyCheck_sound (lookup [w.1,w.2]) (show polyCheck
        (T + -(T*(A*A + -(B*B))))
        ((T*(PE.one+A))*(T + -(T*A)) + T*(A*A+B*B + -PE.one)) = true from by decide +kernel)
    rw [show D w=𝟙 from hw,add_neg_cancel,mul_zero,add_zero] at he
    exact he

theorem chord_half_le (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        chord (half i z) ≤ halfR*chord z := by
    obtain ⟨hw,he⟩ := half_square i z hz hs
    have h := chord_square (half i z) hw
    rw [he] at h
    have hl := TreeR.add_le_add_left (𝟙:F) (half_re_nonneg i z)
    rw [add_zero] at hl
    have hm := TreeR.mul_le_mul_of_nonneg_left two_nonneg hl
    rw [mul_one] at hm
    have hh := TreeR.mul_le_mul_of_nonneg_left (chord_nonneg (half i z)) hm
    rw [mul_comm (chord (half i z)) two,mul_comm (chord (half i z)) _,← h] at hh
    have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt half_pos) hh
    rwa [← mul_assoc,half_two,one_mul] at hb

def gap (i : Bool) (z : C) (k : TreeN) : F := r84C_sqrtR (chord (rootAt i z k))

theorem gap_nonneg (i : Bool) (z : C) (k : TreeN) : 𝟘≤gap i z k := r84C_sqrtR_nonneg _

theorem gap_sq (i : Bool) (z : C) (k : TreeN) : gap i z k*gap i z k=chord (rootAt i z k) :=
    r84C_sqrtR_square _ (chord_nonneg _)

theorem gap_chord_step (i : Bool) (z : C) (k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        chord (rootAt i z (s k))≤halfR*chord (rootAt i z k) := by
    have h := rootAt_spec i z hz hs k
    exact chord_half_le i _ h.1 h.2.1

theorem gap_step (i : Bool) (z : C) (k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        gap i z (s k) ≤ threeQuarterR*gap i z k := by
    apply r67C_le_of_sq_le _ _ (c109_mul_nonneg three_quarter_nonneg (gap_nonneg i z k))
    rw [gap_sq,mul_mul_mul_comm,gap_sq]
    have ht := TreeR.mul_le_mul_of_nonneg_left (chord_nonneg (rootAt i z k)) half_le_three_quarter_sq
    rw [mul_comm (chord (rootAt i z k)) halfR,mul_comm (chord (rootAt i z k)) _] at ht
    exact TreeR.le_trans (gap_chord_step i z k hz hs) ht

theorem gap_double_step (i : Bool) (z : C) (k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        gap i z (s (s k)) ≤ halfR*gap i z k := by
    apply r67C_le_of_sq_le _ _ (c109_mul_nonneg (TreeR.le_of_lt half_pos) (gap_nonneg i z k))
    rw [gap_sq,mul_mul_mul_comm,half_sq,gap_sq]
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt half_pos) (gap_chord_step i z k hz hs)
    rw [← mul_assoc,half_sq] at h
    exact TreeR.le_trans (gap_chord_step i z (s k) hz hs) h

theorem three_quarter_le_one : threeQuarterR ≤ 𝟙 := by
    unfold threeQuarterR
    rw [← ofQ_one]
    exact ofQ_le_ofQ (by decide +kernel)

theorem four_nonneg : 𝟘≤four := c109_add_nonneg two_nonneg two_nonneg

theorem gap_monostep (i : Bool) (z : C) (k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        gap i z (s k) ≤ gap i z k := by
    have h := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg i z k) three_quarter_le_one
    rw [mul_one,mul_comm (gap i z k) threeQuarterR] at h
    exact TreeR.le_trans (gap_step i z k hz hs) h

theorem gap_mono (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) {k j : TreeN}
        (h : L k j) : gap i z j ≤ gap i z k := by
    have aux : ∀ d : TreeN, gap i z (k+d) ≤ gap i z k := by
      intro d
      induction d with
      | nil => change gap i z (k+o) ≤ gap i z k; rw [TreeN.add_zero]; exact TreeR.le_refl _
      | cons c d ih =>
        cases c
        change gap i z (k+s d) ≤ gap i z k
        rw [TreeN.add_succ]
        exact TreeR.le_trans (gap_monostep i z (k+d) hz hs) ih
    obtain ⟨d,hd⟩ := TreeN.exists_of_le h
    rw [hd]
    exact aux d

theorem gap_zero_le (i : Bool) (z : C) (hz : G z) : gap i z o≤two := by
    apply r67C_le_of_sq_le _ _ two_nonneg
    rw [gap_sq]
    change chord z≤two*two
    rw [chord_linear z hz]
    have hb := (CNNA.PaperFNativeSampling.unit_coord_bounds z hz).2.1
    have hc := TreeR.neg_le_neg hb
    rw [neg_neg] at hc
    have ht := TreeR.mul_le_mul_of_nonneg_left two_nonneg hc
    rw [mul_neg,mul_one] at ht
    have h := TreeR.neg_le_neg ht
    rw [neg_neg] at h
    have he : two*two=two+two := by
      change two*(𝟙+𝟙)=two+two
      rw [left_distrib,mul_one]
    rw [he]
    exact TreeR.add_le_add_left two h

theorem eps_double (k : TreeN) : two*ofQ (eps (K := QStar) (s k))=ofQ (eps k) := by
    unfold two
    rw [right_distrib,one_mul,← ofQ_add,eps_succ_add]

theorem gap_even (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) (k : TreeN) :
        gap i z (k+k) ≤ two*ofQ (eps (K := QStar) k) := by
    induction k with
    | nil =>
      change gap i z o≤two*ofQ (eps (K := QStar) o)
      rw [eps_zero,ofQ_one,mul_one]
      exact gap_zero_le i z hz
    | cons h k ih =>
      cases h
      change gap i z (s k+s k) ≤ two*ofQ (eps (K := QStar) (s k))
      rw [TreeN.succ_add,TreeN.add_succ,eps_double]
      have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt half_pos) ih
      rw [← mul_assoc,half_two,one_mul] at h
      exact TreeR.le_trans (gap_double_step i z (k+k) hz hs) h

def budget (i : Bool) (z : C) (k : TreeN) : F := four*gap i z k

theorem budget_nonneg (i : Bool) (z : C) (k : TreeN) : 𝟘≤budget i z k := c109_mul_nonneg four_nonneg (gap_nonneg i z k)

theorem budget_step (i : Bool) (z : C) (k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        gap i z (s k) ≤ budget i z k + -budget i z (s k) := by
    have hc : four*threeQuarterR ≤ two+𝟙 := by
      unfold four two threeQuarterR
      rw [← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_add,← ofQ_mul]
      exact ofQ_le_ofQ (by decide +kernel)
    have h := TreeR.mul_le_mul_of_nonneg_left four_nonneg (gap_step i z k hz hs)
    rw [← mul_assoc] at h
    have h' := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg i z k) hc
    rw [mul_comm (gap i z k) (four*threeQuarterR),mul_comm (gap i z k) (two+𝟙)] at h'
    have h₀ := TreeR.add_le_add (gap_monostep i z k hz hs) (TreeR.le_trans h h')
    have hex : gap i z k+(two+𝟙)*gap i z k=four*gap i z k := by
      let X := PE.var o
      let T := PE.one+PE.one
      exact polyCheck_sound (lookup [gap i z k]) (show polyCheck (X+(T+PE.one)*X) ((T+T)*X)=true from by decide +kernel)
    rw [hex] at h₀
    apply c109_le_of_sub_nonneg
    have hh := TreeR.add_le_add_right (-(gap i z (s k)+four*gap i z (s k))) h₀
    rw [add_neg_cancel,neg_add] at hh
    unfold budget
    rw [add_comm (-gap i z (s k)) (-(four*gap i z (s k))),← add_assoc] at hh
    exact hh

theorem sub_eq_chord (w : C) : D (csub w U)=chord w := by
    let X := PE.var o
    let Y := PE.var (s o)
    let A := X + -PE.one
    let B := Y + -PE.zero
    let E := PE.one + -X
    let H := PE.zero + -Y
    exact polyCheck_sound (lookup [w.1,w.2]) (show polyCheck (A*A+B*B) (E*E+H*H)=true from by decide +kernel)

theorem step_norm_sq (i : Bool) (z : C) (n k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        D (csub (approxRoot i z n (s k)) (approxRoot i z n k))≤chord (rootAt i z (s k)) := by
    let a := approxRoot i z n k
    let w := rootAt i z (s k)
    have ha := approx_unit i z n k hz hs
    rcases approx_step i z n k hz hs with h|h
    · rw [h]
      have he : D (csub a a)=𝟘 := by
        change (a.1 + -a.1)*(a.1 + -a.1)+(a.2 + -a.2)*(a.2 + -a.2)=(𝟘:F)
        rw [add_neg_cancel,add_neg_cancel,zero_mul,add_zero]
      change D (csub a a)≤chord w
      rw [he]
      exact chord_nonneg _
    · rw [h]
      have he : csub (M w a) a = M a (csub w U) := by
        change cadd (M w a) (cneg a) = M a (cadd w (cneg U))
        rw [cmul_add,cmul_neg,r173Rotation_mul_one,r173Rotation_mul_comm w a]
      change D (csub (M w a) a)≤chord w
      rw [he,r173Rotation_norm_mul,show D a=𝟙 from ha,one_mul,sub_eq_chord]
      exact TreeR.le_refl _

theorem coordinates_le (y : C) (g : F) (hg : 𝟘≤g) (hd : D y≤g*g) :
        y.1≤g ∧ -y.1≤g ∧ y.2≤g ∧ -y.2≤g := by
    have h₁ := TreeR.add_le_add_right (y.1*y.1) (c109_mul_self_nonneg y.2)
    rw [zero_add,add_comm (y.2*y.2)] at h₁
    have h₂ := TreeR.add_le_add_left (y.2*y.2) (c109_mul_self_nonneg y.1)
    rw [add_zero,add_comm (y.2*y.2)] at h₂
    have he₁ := TreeR.le_trans h₁ hd
    have he₂ := TreeR.le_trans h₂ hd
    refine ⟨r67C_le_of_sq_le _ _ hg he₁,?_,r67C_le_of_sq_le _ _ hg he₂,?_⟩
    · apply r67C_le_of_sq_le _ _ hg
      rwa [neg_mul_neg]
    · apply r67C_le_of_sq_le _ _ hg
      rwa [neg_mul_neg]

def coord (j : Bool) (z : C) : F := if j then z.1 else z.2

theorem coordinate_step (i j : Bool) (z : C) (n k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        let a := coord j (approxRoot i z n k)
        let b := coord j (approxRoot i z n (s k))
        let B := budget i z k + -budget i z (s k)
        b ≤ a+B ∧ a ≤ b+B := by
    dsimp only
    let y := csub (approxRoot i z n (s k)) (approxRoot i z n k)
    have hd : D y ≤ gap i z (s k)*gap i z (s k) := by
      rw [gap_sq]
      exact step_norm_sq i z n k hz hs
    obtain ⟨h₁,h₂,h₃,h₄⟩ := coordinates_le y _ (gap_nonneg i z _) hd
    have hb := budget_step i z k hz hs
    cases j
    · change (approxRoot i z n (s k)).2 ≤ (approxRoot i z n k).2 + _ ∧
          (approxRoot i z n k).2 ≤ (approxRoot i z n (s k)).2 + _
      change (approxRoot i z n (s k)).2 + -(approxRoot i z n k).2 ≤ _ at h₃
      change -((approxRoot i z n (s k)).2 + -(approxRoot i z n k).2) ≤ _ at h₄
      rw [r87C_idNegSub] at h₄
      constructor
      · have he := TreeR.add_le_add_right ((approxRoot i z n k).2) (TreeR.le_trans h₃ hb)
        rw [add_assoc,neg_add_cancel,add_zero,add_comm _ ((approxRoot i z n k).2)] at he
        exact he
      · have he := TreeR.add_le_add_right ((approxRoot i z n (s k)).2) (TreeR.le_trans h₄ hb)
        rw [add_assoc,neg_add_cancel,add_zero,add_comm _ ((approxRoot i z n (s k)).2)] at he
        exact he
    · change (approxRoot i z n (s k)).1 ≤ (approxRoot i z n k).1 + _ ∧
          (approxRoot i z n k).1 ≤ (approxRoot i z n (s k)).1 + _
      change (approxRoot i z n (s k)).1 + -(approxRoot i z n k).1 ≤ _ at h₁
      change -((approxRoot i z n (s k)).1 + -(approxRoot i z n k).1) ≤ _ at h₂
      rw [r87C_idNegSub] at h₂
      constructor
      · have he := TreeR.add_le_add_right ((approxRoot i z n k).1) (TreeR.le_trans h₁ hb)
        rw [add_assoc,neg_add_cancel,add_zero,add_comm _ ((approxRoot i z n k).1)] at he
        exact he
      · have he := TreeR.add_le_add_right ((approxRoot i z n (s k)).1) (TreeR.le_trans h₂ hb)
        rw [add_assoc,neg_add_cancel,add_zero,add_comm _ ((approxRoot i z n (s k)).1)] at he
        exact he

theorem coordinate_tail (i j : Bool) (z : C) (n k : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) (d : TreeN) :
        let a := coord j (approxRoot i z n k)
        let b := coord j (approxRoot i z n (k+d))
        let B := budget i z k + -budget i z (k+d)
        b ≤ a+B ∧ a ≤ b+B := by
    induction d with
    | nil =>
      dsimp only
      change coord j (approxRoot i z n (k+o))≤coord j (approxRoot i z n k)+(budget i z k + -budget i z (k+o)) ∧
          coord j (approxRoot i z n k)≤coord j (approxRoot i z n (k+o))+(budget i z k + -budget i z (k+o))
      rw [TreeN.add_zero,add_neg_cancel,add_zero]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons h d ih =>
      cases h
      dsimp only at ih ⊢
      change coord j (approxRoot i z n (k+s d))≤coord j (approxRoot i z n k)+(budget i z k + -budget i z (k+s d)) ∧
          coord j (approxRoot i z n k)≤coord j (approxRoot i z n (k+s d))+(budget i z k + -budget i z (k+s d))
      rw [TreeN.add_succ]
      have ht := coordinate_step i j z n (k+d) hz hs
      dsimp only at ht
      have h₁ := TreeR.le_trans ht.1 (TreeR.add_le_add_right (budget i z (k+d) + -budget i z (s (k+d))) ih.1)
      have h₂ := TreeR.le_trans ih.2 (TreeR.add_le_add_right (budget i z k + -budget i z (k+d)) ht.2)
      rw [add_assoc,add_assoc (budget i z k),← add_assoc (-budget i z (k+d)),neg_add_cancel,zero_add] at h₁
      rw [add_assoc,add_comm (budget i z (k+d) + -budget i z (s (k+d))),add_assoc (budget i z k),← add_assoc (-budget i z (k+d)),neg_add_cancel,zero_add] at h₂
      exact ⟨h₁,h₂⟩

def modulus (k : TreeN) : TreeN := s (s (s k))+s (s (s k))

theorem budget_small (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) {k j : TreeN}
        (h : L (modulus k) j) : budget i z j ≤ ofQ (eps (K := QStar) k) := by
    have h₁ := gap_mono i z hz hs h
    have h₂ := gap_even i z hz hs (s (s (s k)))
    have hb := TreeR.mul_le_mul_of_nonneg_left four_nonneg (TreeR.le_trans h₁ h₂)
    have he : four*(two*ofQ (eps (K := QStar) (s (s (s k)))))=
        two*(two*(two*ofQ (eps (K := QStar) (s (s (s k))))) ) := by
      let X := PE.var o
      let T := PE.one+PE.one
      exact polyCheck_sound (lookup [ofQ (eps (K := QStar) (s (s (s k))))])
        (show polyCheck ((T+T)*(T*X)) (T*(T*(T*X)))=true from by decide +kernel)
    rw [he,eps_double,eps_double,eps_double] at hb
    exact hb

theorem coord_cauchy (i j : Bool) (z : C) (n : TreeN) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o))
        (k a b : TreeN) (ha : L (modulus k) a) (hb : L (modulus k) b) :
        coord j (approxRoot i z n a) ≤ coord j (approxRoot i z n b)+ofQ (eps (K := QStar) k) := by
    cases TreeN.le_or_lt a b with
    | inl h =>
      obtain ⟨d,rfl⟩ := TreeN.exists_of_le h
      have ht := (coordinate_tail i j z n a hz hs d).2
      have hp := TreeR.neg_le_neg (budget_nonneg i z (a+d))
      rw [neg_zero] at hp
      have h₁ := TreeR.add_le_add_left (budget i z a) hp
      rw [add_zero] at h₁
      exact TreeR.le_trans ht (TreeR.add_le_add_left _ (TreeR.le_trans h₁ (budget_small i z hz hs ha)))
    | inr h =>
      obtain ⟨d,rfl⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
      have ht := (coordinate_tail i j z n b hz hs d).1
      have hp := TreeR.neg_le_neg (budget_nonneg i z (b+d))
      rw [neg_zero] at hp
      have h₁ := TreeR.add_le_add_left (budget i z b) hp
      rw [add_zero] at h₁
      exact TreeR.le_trans ht (TreeR.add_le_add_left _ (TreeR.le_trans h₁ (budget_small i z hz hs hb)))

def coordName (j : Bool) (z : N) : CSeq QStar := if j then z.1 else z.2

theorem coord_name (j : Bool) (z : N) : mkR (coordName j z)=coord j (value z) := by cases j <;> rfl

def tower (i j : Bool) (z : N) (n : TreeN) (hz : G (value z)) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) :
        TrackedCauchyTower QStar where
    r k := coordName j (approxRootName i z n k)
    ν := modulus
    cauchy := by
      intro k a b ha hb
      rw [coord_name,coord_name,approx_root_name,approx_root_name]
      exact coord_cauchy i j (value z) n hz hs k a b ha hb

def rootLimit (i : Bool) (z : N) (n : TreeN) (hz : G (value z)) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) : C :=
    ((tower i true z n hz hs).limit,(tower i false z n hz hs).limit)

theorem root_limit_converges (i : Bool) (z : N) (n : TreeN) (hz : G (value z)) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) :
        ConvergesTo (fun k => (approxRoot i (value z) n k).1) (rootLimit i z n hz hs).1 ∧
        ConvergesTo (fun k => (approxRoot i (value z) n k).2) (rootLimit i z n hz hs).2 := by
    have h₁ := (tower i true z n hz hs).tower_converges
    have h₂ := (tower i false z n hz hs).tower_converges
    have e₁ : (fun k => mkR ((tower i true z n hz hs).r k)) = fun k => (approxRoot i (value z) n k).1 := by
      funext k
      change mkR (coordName true (approxRootName i z n k)) = _
      rw [coord_name,approx_root_name]
      rfl
    have e₂ : (fun k => mkR ((tower i false z n hz hs).r k)) = fun k => (approxRoot i (value z) n k).2 := by
      funext k
      change mkR (coordName false (approxRootName i z n k)) = _
      rw [coord_name,approx_root_name]
      rfl
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact ⟨h₁,h₂⟩

end CNNA.D2AngleRefinement
