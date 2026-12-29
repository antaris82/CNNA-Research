import AngleRefinement

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames CNNA.D2AngleRefinement
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open LocalStar.SComplex
namespace CNNA.D2AngleLimit
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "N" => CSeq QStar × CSeq QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT

theorem conv_const (z : C) : CConverges (fun _ => z) z :=
    ⟨omegaRealConverges_constant _,omegaRealConverges_constant _⟩

theorem conv_unique {f : TreeN → C} {a b : C} (ha : CConverges f a) (hb : CConverges f b) : a=b :=
    Prod.ext (TreeR.limit_unique ha.1 hb.1) (TreeR.limit_unique ha.2 hb.2)

theorem conv_unit {f : TreeN → C} {a : C} (h : CConverges f a) (hu : ∀ k, G (f k)) : G a := by
    have hc : ConvergesTo (fun n => D (f n)) (D a) :=
      TreeR.converges_add (TreeR.converges_mul h.1 h.1) (TreeR.converges_mul h.2 h.2)
    have he : (fun n => D (f n)) = fun _ => (𝟙:F) := funext hu
    rw [he] at hc
    exact TreeR.limit_unique hc (omegaRealConverges_constant _)

theorem gap_le_eps (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) {k j : TreeN}
        (h : L (modulus k) j) : gap i z j ≤ ofQ (eps (K := QStar) k) := by
    have hf : (𝟙:F)≤D2AngleRefinement.four := by
      unfold D2AngleRefinement.four D2AngleRefinement.two
      rw [← ofQ_one,← ofQ_add,← ofQ_add]
      exact ofQ_le_ofQ (by decide +kernel)
    have hb := TreeR.mul_le_mul_of_nonneg_left (gap_nonneg i z j) hf
    rw [mul_one,mul_comm (gap i z j ) D2AngleRefinement.four] at hb
    exact TreeR.le_trans hb (budget_small i z hz hs h)

theorem root_at_converges (i : Bool) (z : C) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        CConverges (rootAt i z) U := by
    constructor
    · intro k
      refine ⟨modulus k,?_⟩
      intro j hj
      let a := rootAt i z j
      have hg := gap_sq i z j
      obtain ⟨h₁,h₂,_,_⟩ := coordinates_le (csub U a) (gap i z j) (gap_nonneg i z j) (by rw [hg]; exact TreeR.le_refl _)
      change 𝟙 + -a.1≤gap i z j at h₁
      change -(𝟙 + -a.1)≤gap i z j at h₂
      rw [r87C_idNegSub] at h₂
      have hb := gap_le_eps i z hz hs hj
      have e₁ := real_le_add_of_sub_le (TreeR.le_trans h₁ hb)
      have e₂ := real_le_add_of_sub_le (TreeR.le_trans h₂ hb)
      rw [add_comm (ofQ (eps k))] at e₁ e₂
      exact ⟨e₂,e₁⟩
    · intro k
      refine ⟨modulus k,?_⟩
      intro j hj
      let a := rootAt i z j
      have hg := gap_sq i z j
      obtain ⟨_,_,h₁,h₂⟩ := coordinates_le (csub U a) (gap i z j) (gap_nonneg i z j) (by rw [hg]; exact TreeR.le_refl _)
      change 𝟘 + -a.2≤gap i z j at h₁
      change -(𝟘 + -a.2)≤gap i z j at h₂
      rw [r87C_idNegSub] at h₂
      have hb := gap_le_eps i z hz hs hj
      have e₁ := real_le_add_of_sub_le (TreeR.le_trans h₁ hb)
      have e₂ := real_le_add_of_sub_le (TreeR.le_trans h₂ hb)
      rw [add_comm (ofQ (eps k))] at e₁ e₂
      exact ⟨e₂,e₁⟩

theorem ref_add (w : C) (a b : TreeN) : ref w (a+b)=M (ref w a) (ref w b) := by
    induction b with
    | nil => change ref w (a+o)=M (ref w a) U; rw [TreeN.add_zero,r173Rotation_mul_one]
    | cons h n ih =>
      cases h
      change ref w (a+s n)=M (ref w a) (ref w (s n))
      rw [TreeN.add_succ,ref_step,ref_step,ih,← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,r173Rotation_mul_comm w (ref w a)]

theorem ref_power (w : C) (a b : TreeN) : ref (ref w a) b=ref w (b*a) := by
    induction b with
    | nil => change U=ref w (o*a); rw [TreeN.zero_mul]; rfl
    | cons h n ih =>
      cases h
      change ref (ref w a) (s n)=ref w (s n*a)
      rw [ref_step,ih,TreeN.succ_mul,ref_add]

theorem ref_conv {f : TreeN → C} {a : C} (h : CConverges f a) (n : TreeN) :
        CConverges (fun k => ref (f k) n) (ref a n) := by
    induction n with
    | nil => exact conv_const U
    | cons d n ih =>
      cases d
      exact cconv_prod f (fun k => ref (f k) n) a (ref a n) h ih

theorem ref_one_all (n : TreeN) : ref U n=U := by
    induction n with
    | nil => rfl
    | cons h n ih => cases h; change ref U (s n)=U; rw [ref_step,ih,r173Rotation_mul_one]

theorem finite_power_uniform {f : TreeN → C} (h : CConverges f U) (n k : TreeN) :
        ∃ T₀ : TreeN, ∀ j, L T₀ j → ∀ r, L r n →
            RClose (ref (f j) r).1 U.1 (eps k) ∧ RClose (ref (f j) r).2 U.2 (eps k) := by
    induction n with
    | nil =>
      refine ⟨o,fun j _ r hr => ?_⟩
      have he : r=o := TreeN.le_antisymm hr (TreeN.zero_le _)
      rw [he]
      exact ⟨rclose_self _ _ (eps_nonneg _),rclose_self _ _ (eps_nonneg _)⟩
    | cons d n ih =>
      cases d
      obtain ⟨T₀,hN⟩ := ih
      have hc := ref_conv h (s n)
      rw [ref_one_all] at hc
      obtain ⟨A,hA⟩ := hc.1 k
      obtain ⟨B,hB⟩ := hc.2 k
      refine ⟨TreeN.maxN T₀ (TreeN.maxN A B),fun j hj r hr => ?_⟩
      change L r (s n) at hr
      rcases TreeN.eq_or_lt_of_le hr with he|hl
      · rw [he]
        exact ⟨hA j (TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)) hj),
          hB j (TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)) hj)⟩
      · exact hN j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj) r (TreeN.le_of_lt_succ hl)

theorem rest_converges (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        CConverges (fun k => ref (rootAt i z k) (divider n k).2) U := by
    constructor
    · intro k
      obtain ⟨A,hA⟩ := finite_power_uniform (root_at_converges i z hz hs) n k
      exact ⟨A,fun j hj => (hA j hj _ (TreeN.le_of_lt (divider_spec n hn j).2)).1⟩
    · intro k
      obtain ⟨A,hA⟩ := finite_power_uniform (root_at_converges i z hz hs) n k
      exact ⟨A,fun j hj => (hA j hj _ (TreeN.le_of_lt (divider_spec n hn j).2)).2⟩

theorem approximation_product (i : Bool) (z : C) (n k : TreeN) (hn : P o n) (hz : G z) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        M (ref (approxRoot i z n k) n) (ref (rootAt i z k) (divider n k).2)=z := by
    unfold approxRoot
    rw [ref_power,← ref_add,TreeN.mul_comm n (divider n k).1,(divider_spec n hn k).1]
    exact (rootAt_spec i z hz hs k).2.2

theorem root_limit_unit (i : Bool) (z : N) (n : TreeN) (hz : G (value z)) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) : G (rootLimit i z n hz hs) :=
    conv_unit (root_limit_converges i z n hz hs) (fun k => approx_unit i (value z) n k hz hs)

theorem root_limit_endpoint (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z)) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) :
        ref (rootLimit i z n hz hs) n=value z := by
    have h₁ := ref_conv (root_limit_converges i z n hz hs) n
    have h₂ := rest_converges i (value z) n hn hz hs
    have h := cconv_prod _ _ _ _ h₁ h₂
    rw [r173Rotation_mul_one] at h
    have he : (fun k => M (ref (approxRoot i (value z) n k) n) (ref (rootAt i (value z) k) (divider n k).2)) = fun _ => value z := by
      funext k
      exact approximation_product i (value z) n k hn hz hs
    rw [he] at h
    exact conv_unique h (conv_const _)

theorem dyadic_ground_nonneg (i : Bool) (z : C) (hz : G z) (hr : z.1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) (k j : TreeN) (hj : L j (count k)) :
        𝟘≤CNNA.D2AngleGlobal.ground i (rootAt i z k) j := by
    cases k with
    | nil =>
      change L j (s o) at hj
      change 𝟘≤CNNA.D2AngleGlobal.ground i z j
      rcases TreeN.eq_or_lt_of_le hj with he|hl
      · rwa [he]
      · have he : j=o := TreeN.le_antisymm (TreeN.le_of_lt_succ hl) (TreeN.zero_le _)
        rw [he,ground_zero]
        exact TreeR.le_refl _
    | cons h n =>
      cases h
      change L j (count (s n)) at hj
      have ht := rootAt_short i z hz hr hs n
      rcases TreeN.eq_or_lt_of_le hj with he|hl
      · rw [he]; exact ht.1
      · cases j with
        | nil => change 𝟘≤CNNA.D2AngleGlobal.ground i (rootAt i z (s n)) o; rw [ground_zero]; exact TreeR.le_refl _
        | cons d j => cases d; exact TreeR.le_of_lt (ht.2 (s j) (TreeN.zero_lt_succ _) hl)

theorem approx_ground (i : Bool) (z : C) (n k j : TreeN) :
        CNNA.D2AngleGlobal.ground i (approxRoot i z n k) j =
          CNNA.D2AngleGlobal.ground i (rootAt i z k) (j*(divider n k).1) := by
    unfold CNNA.D2AngleGlobal.ground approxRoot
    rw [ref_power]

theorem approx_ground_nonneg (i : Bool) (z : C) (n k j : TreeN) (hn : P o n) (hz : G z) (hr : z.1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) (hj : L j n) :
        𝟘≤CNNA.D2AngleGlobal.ground i (approxRoot i z n k) j := by
    rw [approx_ground]
    have he := (divider_spec n hn k).1
    have hb := TreeN.le_add ((divider n k).1*n) (divider n k).2
    rw [he] at hb
    have ha := TreeN.mul_le_mul_left (divider n k).1 hj
    rw [TreeN.mul_comm (divider n k).1 j] at ha
    exact dyadic_ground_nonneg i z hz hr hs k _ (TreeN.le_trans ha hb)

theorem ground_conv (i : Bool) {f : TreeN → C} {w : C} (h : CConverges f w) (j : TreeN) :
        ConvergesTo (fun k => CNNA.D2AngleGlobal.ground i (f k) j) (CNNA.D2AngleGlobal.ground i w j) := by
    have ht := (ref_conv h j).2
    cases i
    · exact TreeR.converges_neg ht
    · exact ht

theorem root_limit_ground_nonneg (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z)) (hr : (value z).1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) (j : TreeN) (hj : L j n) :
        𝟘≤CNNA.D2AngleGlobal.ground i (rootLimit i z n hz hs) j := by
    have h := ground_conv i (root_limit_converges i z n hz hs) j
    exact omegaConverges_ge_of_eventual_bound _ _ _ h o
      (fun k _ => approx_ground_nonneg i (value z) n k j hn hz hr hs hj)

theorem approx_real_nonneg (i : Bool) (z : C) (n k : TreeN) (hn : L (s (s o)) n) (hk : P o k)
        (hz : G z) (hr : z.1<𝟙) (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        𝟘≤(approxRoot i z n k).1 := by
    let m := (divider n k).1
    let w := approxRoot i z n k
    have hn0 := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hn
    have hm : L (m*n) (count k) := by
      have he := (divider_spec n hn0 k).1
      have hb := TreeN.le_add (m*n) (divider n k).2
      change L (m*n) (count k)
      rw [← he]
      exact hb
    have h2 : L (m+m) (count k) := by
      have h := TreeN.mul_le_mul_left m hn
      rw [TreeN.mul_succ,TreeN.mul_succ,TreeN.mul_zero,TreeN.add_zero] at h
      exact TreeN.le_trans h hm
    cases TreeN.compare m o with
    | eq h =>
      change 𝟘≤(ref (rootAt i z k) m).1
      rw [h]
      exact TreeR.le_of_lt TreeR.zero_lt_one
    | lt h => exact False.elim (TreeN.not_lt_zero _ h)
    | gt h =>
      have hm' := TreeN.lt_of_lt_of_le (TreeN.lt_add_of_pos h) h2
      have kpos := TreeN.pos_iff_succ hk
      obtain ⟨l,hl⟩ := kpos
      have hm'' : P m (count (s l)) := by rwa [← hl]
      have hp : 𝟘 < CNNA.D2AngleGlobal.ground i w (s o) := by
        change 𝟘 < CNNA.D2AngleGlobal.ground i (approxRoot i z n k) (s o)
        rw [approx_ground,TreeN.succ_mul,TreeN.zero_mul,TreeN.add_zero,hl]
        have hp0 : P o (divider n (s l)).1 := by rw [← hl]; exact h
        have hp1 : P (divider n (s l)).1 (count (s l)) := by rw [← hl]; exact hm'
        exact (rootAt_short i z hz hr hs l).2 _ hp0 hp1
      have hg := approx_ground_nonneg i z n k (s (s o)) hn0 hz hr hs hn
      change 𝟘≤CNNA.D2AngleGlobal.ground i w (s (s o)) at hg
      have hrec := ground_rec i w (approx_unit i z n k hz hs) o
      rw [ground_zero,add_zero] at hrec
      rw [hrec] at hg
      apply TreeR.le_of_not_lt
      intro hneg
      have ht := TreeR.add_lt_add_right w.1 hneg
      rw [zero_add] at ht
      have hneg' := TreeR.lt_trans ht hneg
      have hc := TreeR.mul_lt_mul_of_pos_left hp hneg'
      rw [mul_zero,mul_comm (CNNA.D2AngleGlobal.ground i w (s o)) _] at hc
      exact TreeR.not_lt_of_le hg hc

theorem root_limit_real_nonneg (i : Bool) (z : N) (n : TreeN) (hn : L (s (s o)) n) (hz : G (value z)) (hr : (value z).1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) : 𝟘≤(rootLimit i z n hz hs).1 := by
    exact omegaConverges_ge_of_eventual_bound _ _ _ (root_limit_converges i z n hz hs).1 (s o)
      (fun k hk => approx_real_nonneg i (value z) n k hn (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hk) hz hr hs)

theorem ground_first_square (i : Bool) (w : C) :
        CNNA.D2AngleGlobal.ground i w (s o)*CNNA.D2AngleGlobal.ground i w (s o) = w.2*w.2 := by
    unfold CNNA.D2AngleGlobal.ground
    rw [ref_one]
    cases i
    · exact neg_mul_neg _ _
    · rfl

theorem chord_le_ground (i : Bool) (w : C) (hw : G w) (hre : 𝟘≤w.1) :
        let g := CNNA.D2AngleGlobal.ground i w (s o)
        chord w≤(g+g)*(g+g) := by
    dsimp only
    let g := CNNA.D2AngleGlobal.ground i w (s o)
    have hb := (unit_coord_bounds w hw).1
    have hsq := TreeR.mul_le_mul_of_nonneg_left hre hb
    rw [mul_one] at hsq
    have hsub := TreeR.add_le_add_right (-w.1) hsq
    rw [add_neg_cancel] at hsub
    have he : 𝟙+ -w.1 = w.2*w.2 + (w.1*w.1 + -w.1) := by
      rw [← show w.1*w.1+w.2*w.2=𝟙 from hw,add_comm (w.1*w.1),add_assoc]
    have h₁ := TreeR.add_le_add_left (w.2*w.2) hsub
    rw [add_zero,← he] at h₁
    have h₂ := TreeR.mul_le_mul_of_nonneg_left two_nonneg h₁
    have hc : chord w=two*(𝟙 + -w.1) := by
      rw [chord_linear w hw]
      unfold two
      rw [left_distrib,mul_one,mul_neg]
    rw [← hc,← ground_first_square i w] at h₂
    change chord w ≤ (g+g)*(g+g)
    have hex : (g+g)*(g+g)=two*(g*g)+two*(g*g) := by
      let X := PE.var o
      let T := PE.one+PE.one
      exact polyCheck_sound (lookup [g]) (show polyCheck ((X+X)*(X+X)) (T*(X*X)+T*(X*X))=true from by decide +kernel)
    rw [hex]
    have ht := TreeR.add_le_add_left (two*(g*g)) (c109_mul_nonneg two_nonneg (c109_mul_self_nonneg g))
    rw [add_zero] at ht
    exact TreeR.le_trans h₂ ht

theorem power_step_norm (w : C) (hw : G w) (j : TreeN) :
        D (csub (ref w (s j)) (ref w j))=chord w := by
    let a := ref w j
    have ha : G a := by
      unfold a ref r173RotationUnit
      rw [desired_norm U _ (fun _ => hw)]
      exact r173Rotation_one_unit
    rw [ref_step]
    have he : csub (M w a) a = M a (csub w U) := by
      change cadd (M w a) (cneg a) = M a (cadd w (cneg U))
      rw [cmul_add,cmul_neg,r173Rotation_mul_one,r173Rotation_mul_comm w a]
    change D (csub (M w a) a)=chord w
    rw [he,r173Rotation_norm_mul,show D a=𝟙 from ha,one_mul,sub_eq_chord]

theorem power_real_bound (w : C) (hw : G w) (g : F) (hg : 𝟘≤g) (hd : chord w≤g*g) (n : TreeN) :
        (𝟙:F)≤(ref w n).1+natR n*g := by
    induction n with
    | nil =>
      change 𝟙≤𝟙+natR o*g
      rw [show (natR o:F)=𝟘 from ofQ_zero,zero_mul,add_zero]
      exact TreeR.le_refl _
    | cons h n ih =>
      cases h
      let a := ref w n
      let b := ref w (s n)
      have hn : D (csub b a)≤g*g := by rw [power_step_norm w hw n]; exact hd
      obtain ⟨_,h₂,_,_⟩ := coordinates_le (csub b a) g hg hn
      change -(b.1 + -a.1) ≤ g at h₂
      rw [r87C_idNegSub] at h₂
      have he := real_le_add_of_sub_le h₂
      rw [add_comm g b.1] at he
      have ht := TreeR.add_le_add_right (natR n*g) he
      have hex : g+natR n*g = natR (s n)*g := by rw [HeldBudget.count_succ,right_distrib,one_mul]
      rw [add_assoc,hex] at ht
      exact TreeR.le_trans ih ht

theorem first_ground_positive (i : Bool) (w z : C) (n : TreeN) (hw : G w) (hre : 𝟘≤w.1)
        (hg : 𝟘≤CNNA.D2AngleGlobal.ground i w (s o)) (hr : z.1<𝟙) (he : ref w n=z) :
        𝟘<CNNA.D2AngleGlobal.ground i w (s o) := by
    let g := CNNA.D2AngleGlobal.ground i w (s o)
    have h := power_real_bound w hw (g+g) (c109_add_nonneg hg hg) (chord_le_ground i w hw hre) n
    rw [he] at h
    have ht := TreeR.lt_of_lt_of_le hr h
    have ht' := TreeR.add_lt_add_right (-z.1) ht
    rw [add_neg_cancel,add_assoc,add_comm (natR n*(g+g)),← add_assoc,add_neg_cancel,zero_add] at ht'
    have he' : natR n*(g+g)=((natR n)*two)*g := by
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [natR n,g]) (show polyCheck (X*(Y+Y)) ((X*(PE.one+PE.one))*Y)=true from by decide +kernel)
    rw [he'] at ht'
    rcases TreeR.apart_of_apart_mul_right (Or.inr ht') with hn|hp
    · exact False.elim (TreeR.not_lt_of_le hg hn)
    · exact hp

theorem interior_positive (i : Bool) (w : C) (n : TreeN) (hw : G w)
        (hn : ∀ j, L j n → 𝟘≤CNNA.D2AngleGlobal.ground i w j)
        (hfirst : 𝟘<CNNA.D2AngleGlobal.ground i w (s o)) (j : TreeN) (hj0 : P o j) (hjn : P j n) :
        𝟘<CNNA.D2AngleGlobal.ground i w j := by
    induction j with
    | nil => exact False.elim (TreeN.lt_irrefl _ hj0)
    | cons d j ih =>
      cases d
      cases j with
      | nil => exact hfirst
      | cons e j =>
        cases e
        change P (s (s j)) n at hjn
        have hp := ih (TreeN.zero_lt_succ _) (TreeN.lt_trans (TreeN.lt_succ_self _) hjn)
        change 𝟘 < CNNA.D2AngleGlobal.ground i w (s j) at hp
        have hpp := hn (s (s (s j))) (TreeN.succ_le_of_lt hjn)
        have hsum := c109_pos_add hpp hp
        rw [ground_rec i w hw (s j)] at hsum
        rcases TreeR.apart_of_apart_mul_right (Or.inr hsum) with ha|ha
        · exact False.elim (TreeR.not_lt_of_le (hn _ (TreeN.le_of_lt hjn)) ha)
        · exact ha

theorem root_limit_short (i : Bool) (z : N) (n : TreeN) (hn : L (s (s o)) n) (hz : G (value z)) (hr : (value z).1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) : ShortArc (rootLimit i z n hz hs) n := by
    let w := rootLimit i z n hz hs
    have hn0 := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hn
    have hw := root_limit_unit i z n hz hs
    have hre := root_limit_real_nonneg i z n hn hz hr hs
    have he := root_limit_endpoint i z n hn0 hz hs
    have hnon := root_limit_ground_nonneg i z n hn0 hz hr hs
    have hg := first_ground_positive i w (value z) n hw hre
        (hnon (s o) (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hn)) hr he
    exact ⟨i,hnon n (TreeN.le_refl _),fun j hj hj' => interior_positive i w n hw hnon hg j hj hj'⟩

theorem signed_short_root (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z) (hr : z.1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        ∃ w : C, G w ∧ ShortArc w n ∧ ref w n=z := by
    cases n with
    | nil => exact False.elim (TreeN.lt_irrefl _ hn)
    | cons h n =>
      cases h
      cases n with
      | nil =>
        refine ⟨z,hz,⟨i,hs,?_⟩,ref_one z⟩
        intro j hj hj'
        change P j (s o) at hj'
        exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ hj') hj)
      | cons d n =>
        cases d
        change ∃ w : C, G w ∧ ShortArc w (s (s n)) ∧ ref w (s (s n))=z
        have hn' : L (s (s o)) (s (s n)) := TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))
        obtain ⟨rx,hx⟩ := TreeR.exists_rep z.1
        obtain ⟨ry,hy⟩ := TreeR.exists_rep z.2
        let t : N := (rx,ry)
        have ht : value t=z := Prod.ext hx hy
        rw [← ht] at hz hr hs ⊢
        exact ⟨rootLimit i t (s (s n)) hz hs,root_limit_unit i t _ hz hs,
          root_limit_short i t _ hn' hz hr hs,root_limit_endpoint i t _ (TreeN.zero_lt_succ _) hz hs⟩

theorem signed_global_attainment (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z) (hr : z.1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        ∃ w : C, G w ∧ ref w n=z ∧
          ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=z →
            chordSum U (fun _ => w) n ≤ chordSum U v n := by
    obtain ⟨w,hw,ha,he⟩ := signed_short_root i z n hn hz hr hs
    exact ⟨w,hw,he,fun v hv h => global_min w v n hw hv ha (h.trans he.symm)⟩

theorem signed_bank_attainment (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z) (hr : z.1<𝟙)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x : C) (hu : G u) :
        ∃ w : C, G w ∧ ref w n=z ∧ ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=z →
          let t := turns u (fun _ => w)
          let a := turns u v
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
            CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
            inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n ∧
          (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
            (natR n*baseCost b+cl104A b*(natR n*((𝟙+𝟙) + -((𝟙+𝟙)*w.1))))*D x := by
    obtain ⟨w,hw,ha,he⟩ := signed_short_root i z n hn hz hr hs
    refine ⟨w,hw,he,?_⟩
    intro v hv h
    exact bank_minimum_with_value p c b u x w v n hu hw hv (Or.inr ha) (h.trans he.symm)

theorem unit_real_one (z : C) (hz : G z) (hr : z.1=𝟙) : z=U := by
    have he : z.1*z.1+z.2*z.2=𝟙 := hz
    rw [hr,mul_one] at he
    have h₀ := congrArg (fun t : F => -𝟙+t) he
    rw [← add_assoc,neg_add_cancel,zero_add] at h₀
    have hi : z.2=𝟘 := by
      apply TreeR.eq_of_not_not_eq
      intro h
      exact TreeR.mul_ne_zero' h h h₀
    exact Prod.ext hr hi

theorem half_one (i : Bool) : half i U=U := by
    have hs : 𝟘≤CNNA.D2AngleGlobal.ground i U (s o) := by
      unfold CNNA.D2AngleGlobal.ground
      rw [ref_one]
      cases i
      · change 𝟘≤ -(𝟘:F)
        rw [neg_zero]
        exact TreeR.le_refl _
      · exact TreeR.le_refl _
    let w := half i U
    obtain ⟨hw,he⟩ := half_square i U r173Rotation_one_unit hs
    have hu : w.1*w.1+w.2*w.2=𝟙 := hw
    have hd : w.1*w.1 + -(w.2*w.2)=𝟙 := congrArg Prod.fst he
    rw [← hu] at hd
    have hc := congrArg (fun t : F => -(w.1*w.1)+t) hd
    rw [← add_assoc,neg_add_cancel,zero_add] at hc
    rw [← add_assoc,neg_add_cancel,zero_add] at hc
    have hsum : w.2*w.2+w.2*w.2=𝟘 := by
      calc
        w.2*w.2+w.2*w.2 = -(w.2*w.2)+w.2*w.2 := congrArg (fun t : F => t+w.2*w.2) hc.symm
        _ = 𝟘 := neg_add_cancel _
    have hp := c109_mul_self_nonneg w.2
    have hle := TreeR.add_le_add_left (w.2*w.2) hp
    rw [add_zero,hsum] at hle
    have h0 := TreeR.le_antisymm hle hp
    have hi : w.2=𝟘 := by
      apply TreeR.eq_of_not_not_eq
      intro h
      exact TreeR.mul_ne_zero' h h h0
    rw [hi,zero_mul,add_zero] at hu
    have hr : w.1=𝟙 := by
      apply r83C_nonneg_square_root_unique _ _ (half_re_nonneg i U) (TreeR.le_of_lt TreeR.zero_lt_one)
      rwa [mul_one]
    exact Prod.ext hr hi

theorem root_at_one (i : Bool) (k : TreeN) : rootAt i U k=U := by
    induction k with
    | nil => rfl
    | cons h n ih =>
      cases h
      change half i (rootAt i U n)=U
      rw [ih,half_one]

theorem root_limit_one (i : Bool) (z : N) (n : TreeN) (hz : G (value z))
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o)) (he : value z=U) : rootLimit i z n hz hs=U := by
    have hc : CConverges (approxRoot i (value z) n) (rootLimit i z n hz hs) := root_limit_converges i z n hz hs
    have h : approxRoot i (value z) n = fun _ => U := by
      funext k
      unfold approxRoot
      rw [he,root_at_one,ref_one_all]
    rw [h] at hc
    exact conv_unique hc (conv_const _)

theorem root_limit_global (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z))
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i (value z) (s o))
        (v : TreeN → C) (hv : ∀ j, G (v j)) (hend : desired U v n=value z) :
        chordSum U (fun _ => rootLimit i z n hz hs) n ≤ chordSum U v n := by
    cases n with
    | nil => exact False.elim (TreeN.lt_irrefl _ hn)
    | cons h m =>
      cases h
      cases m with
      | nil =>
        have he := root_limit_endpoint i z (s o) (TreeN.zero_lt_succ _) hz hs
        rw [ref_one] at he
        change chord (rootLimit i z (s o) hz hs)+𝟘 ≤ chord (v o)+𝟘
        change M (v o) U=value z at hend
        rw [r173Rotation_mul_one] at hend
        rw [he,hend]
        exact TreeR.le_refl _
      | cons d m =>
        cases d
        let n := s (s m)
        let w := rootLimit i z n hz hs
        have hn' : L (s (s o)) n := TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))
        have hw := root_limit_unit i z n hz hs
        have hEnd := root_limit_endpoint i z n (TreeN.zero_lt_succ _) hz hs
        change chordSum U (fun _ => w) n ≤ chordSum U v n
        apply TreeR.le_of_not_lt
        intro hbad
        have hnot : ¬ (value z).1<𝟙 := by
          intro hr
          have ha := root_limit_short i z n hn' hz hr hs
          exact TreeR.not_lt_of_le (global_min w v n hw hv ha (hend.trans hEnd.symm)) hbad
        have hreal : (value z).1=𝟙 := TreeR.le_antisymm (unit_coord_bounds _ hz).1 (TreeR.le_of_not_lt hnot)
        have he := unit_real_one (value z) hz hreal
        have hwU : w=U := root_limit_one i z n hz hs he
        rw [hwU,chord_sum_one] at hbad
        exact TreeR.not_lt_of_le (chord_sum_nonneg v n) hbad

theorem signed_attainment_total (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) :
        ∃ w : C, G w ∧ ref w n=z ∧
          ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=z →
            chordSum U (fun _ => w) n ≤ chordSum U v n := by
    obtain ⟨rx,hx⟩ := TreeR.exists_rep z.1
    obtain ⟨ry,hy⟩ := TreeR.exists_rep z.2
    let t : N := (rx,ry)
    have ht : value t=z := Prod.ext hx hy
    rw [← ht] at hz hs ⊢
    exact ⟨rootLimit i t n hz hs,root_limit_unit i t n hz hs,root_limit_endpoint i t n hn hz hs,
      fun v hv he => root_limit_global i t n hn hz hs v hv he⟩

theorem signed_bank_attainment_total (i : Bool) (z : C) (n : TreeN) (hn : P o n) (hz : G z)
        (hs : 𝟘≤CNNA.D2AngleGlobal.ground i z (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x : C) (hu : G u) :
        ∃ w : C, G w ∧ ref w n=z ∧ ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=z →
          let t := turns u (fun _ => w)
          let a := turns u v
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
            CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
            inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n ∧
          (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
            (natR n*baseCost b+cl104A b*(natR n*((𝟙+𝟙) + -((𝟙+𝟙)*w.1))))*D x := by
    obtain ⟨w,hw,he,hopt⟩ := signed_attainment_total i z n hn hz hs
    refine ⟨w,hw,he,?_⟩
    intro v hv hend
    have h₃ := hopt v hv hend
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [bank_reaches p c b u x _ _ _ hu (TreeN.le_refl _),
          bank_reaches p c b u x _ _ _ hu (TreeN.le_refl _),turns_desired u x v n,
          turns_desired u x (fun _ => w) n,hend]
      rw [← he]
      rfl
    · have h₁ := CNNA.HeldRefinement.actual_cost_split p c b u x (turns u (fun _ => w)) n hu (turns_unit u _ hu (fun _ => hw))
      have h₂ := CNNA.HeldRefinement.actual_cost_split p c b u x (turns u v) n hu (turns_unit u v hu hv)
      dsimp only at h₁ h₂
      rw [h₁,h₂]
      apply TreeR.add_le_add_left
      rw [← turns_chords u (fun _ => w) hu n,← turns_chords u v hu n] at h₃
      have h₄ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_amplitude_pos b)) h₃
      have h₅ := TreeR.mul_le_mul_of_nonneg_left (CNNA.HeldRefinement.recip_nonneg b) h₄
      have h₆ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) h₅
      rw [mul_comm (D x),mul_comm (D x)] at h₆
      exact h₆
    · rw [← chord_linear w hw]
      exact actual_uniform_cost p c b u x w n hu hw

end CNNA.D2AngleLimit
