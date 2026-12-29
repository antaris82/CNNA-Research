import AngleGlobal
import Phase3_0271.LagCesaro

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.D2AngleDyadic
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT

def half (i : Bool) (z : C) : C := if i then r86D_upperCandidate z else r87C_lowerCandidate z

theorem ref_one (z : C) : ref z (s o) = z := by
    change M z U=z
    exact r173Rotation_mul_one z

theorem ref_two (z : C) : ref z (s (s o)) = M z z := by rw [ref_step,ref_one]

theorem unit_modulus (z : C) (hz : G z) : r86D_complexModulus z = 𝟙 := by
    apply r83C_nonneg_square_root_unique _ _ (r86D_complexModulus_nonneg z) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [r86D_complexModulus_square,show D z=𝟙 from hz,mul_one]

theorem half_re_nonneg (i : Bool) (z : C) : 𝟘 ≤ (half i z).1 := by
    cases i <;> exact r86D_upperCandidate_re_nonneg z

theorem half_re_pos (i : Bool) (z : C) (hz : G z) (hr : 𝟘 ≤ z.1) : 𝟘 < (half i z).1 := by
    let h : F := ofQ (eps (K := QStar) TreeN.one)
    have hp : 𝟘 < h := by unfold h; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
    have ht : 𝟘 < (r86D_complexModulus z+z.1)*h := by
      rw [unit_modulus z hz,add_comm]
      exact TreeR.mul_pos (c109_pos_add hr TreeR.zero_lt_one) hp
    have hs := r84C_sqrtR_square _ (TreeR.le_of_lt ht)
    have hv := CNNA.QuietTerminal.pos_of_pos_square _ (r84C_sqrtR_nonneg _) (by rwa [hs])
    cases i <;> exact hv

theorem half_im_pos (i : Bool) (z : C) (hz : G z) (hr : z.1 < 𝟙) :
        𝟘 < ground i (half i z) (s o) := by
    let h : F := ofQ (eps (K := QStar) TreeN.one)
    have hp : 𝟘 < h := by unfold h; rw [← ofQ_zero]; exact ofQ_lt_ofQ (eps_pos _)
    have hgap := TreeR.add_lt_add_right (-z.1) hr
    rw [add_neg_cancel] at hgap
    have ht : 𝟘 < (r86D_complexModulus z + -z.1)*h := by
      rw [unit_modulus z hz]
      exact TreeR.mul_pos hgap hp
    have hs := r84C_sqrtR_square _ (TreeR.le_of_lt ht)
    have hv := CNNA.QuietTerminal.pos_of_pos_square _ (r84C_sqrtR_nonneg _) (by rwa [hs])
    unfold CNNA.D2AngleGlobal.ground
    rw [ref_one]
    cases i
    · change 𝟘 < -(-r84C_sqrtR ((r86D_complexModulus z + -z.1)*h))
      rwa [neg_neg]
    · exact hv

theorem half_square (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) :
        G (half i z) ∧ M (half i z) (half i z) = z := by
    unfold CNNA.D2AngleGlobal.ground at hs
    rw [ref_one] at hs
    cases i
    · change 𝟘 ≤ -z.2 at hs
      have hh := TreeR.neg_le_neg hs
      rw [neg_neg,neg_zero] at hh
      have he := r87C_lower_root z hh
      exact ⟨root_unit z _ hz he,he⟩
    · change 𝟘 ≤ z.2 at hs
      have he := r87C_upper_root z hs
      exact ⟨root_unit z _ hz he,he⟩

theorem half_ref_double (z w : C) (he : M w w = z) (k : TreeN) : ref w (k+k) = ref z k := by
    induction k with
    | nil => rfl
    | cons h n ih =>
      cases h
      change ref w (s n+s n) = ref z (s n)
      rw [TreeN.succ_add,TreeN.add_succ,ref_step,ref_step,← r173Rotation_mul_assoc,he,ih,← ref_step]

theorem half_ground_double (i : Bool) (z w : C) (he : M w w = z) (k : TreeN) :
        ground i w (k+k) = ground i z k := by
    unfold CNNA.D2AngleGlobal.ground
    rw [half_ref_double z w he k]

def DirectedShort (i : Bool) (w : C) (n : TreeN) : Prop := 𝟘 ≤ ground i w n ∧
        ∀ j, P o j → P j n → 𝟘 < ground i w j

theorem half_short_two (i : Bool) (z : C) (hz : G z) (hr : z.1<𝟙) (hs : 𝟘 ≤ ground i z (s o)) :
        DirectedShort i (half i z) (s (s o)) ∧ ref (half i z) (s (s o)) = z := by
    obtain ⟨_,he⟩ := half_square i z hz hs
    have h : ref (half i z) (s (s o)) = z := (ref_two _).trans he
    refine ⟨⟨?_,?_⟩,h⟩
    · change 𝟘 ≤ ground i (half i z) (s o+s o)
      rwa [half_ground_double i z (half i z) he (s o)]
    · intro j hj hj'
      have h' : j=s o := TreeN.le_antisymm (TreeN.le_of_lt_succ hj') (TreeN.succ_le_of_lt hj)
      rw [h']
      exact half_im_pos i z hz hr

theorem double_lt_reflect {k n : TreeN} (h : P (k+k) (n+n)) : P k n := by
    cases TreeN.compare k n with
    | lt h => exact h
    | eq h' => rw [h'] at h; exact False.elim (TreeN.lt_irrefl _ h)
    | gt h' =>
      have ha := TreeN.add_lt_add_left k h'
      have hb := TreeN.add_lt_add_right n h'
      exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_trans h (TreeN.lt_trans hb ha)))

theorem odd_lt_reflect {k n : TreeN} (h : P (s (k+k)) (n+n)) : P k n :=
    double_lt_reflect (TreeN.lt_trans (TreeN.lt_succ_self _) h)

theorem double_short (i : Bool) (z w : C) (hw : G w) (he : M w w=z) (hr : 𝟘 < w.1)
        (n : TreeN) (hn : P (s o) n)
        (hEnd : 𝟘 ≤ ground i z n) (hInt : ∀ j, P o j → P j n → 𝟘 < ground i z j) :
        DirectedShort i w (n+n) := by
    refine ⟨?_,?_⟩
    · rwa [half_ground_double i z w he n]
    · intro j hj hj'
      obtain ⟨k,hk|hk⟩ := CNNA.PaperELag.parity j
      · rw [hk] at hj hj' ⊢
        rw [half_ground_double i z w he k]
        have h0 : P o k := by
          cases k with
          | nil => exact False.elim (TreeN.lt_irrefl _ hj)
          | cons d n => cases d; exact TreeN.zero_lt_succ _
        exact hInt k h0 (double_lt_reflect hj')
      · rw [hk] at hj' ⊢
        have hkn := odd_lt_reflect hj'
        have hsn := TreeN.succ_le_of_lt hkn
        have hstep := ground_rec i w hw (k+k)
        have e : s (s (k+k))=s k+s k := by rw [TreeN.succ_add,TreeN.add_succ]
        rw [e,half_ground_double i z w he (s k),half_ground_double i z w he k] at hstep
        have hL : 𝟘 ≤ ground i z k := by
          cases k with
          | nil =>
            change 𝟘 ≤ ground i z o
            rw [ground_zero]
            exact TreeR.le_refl _
          | cons d k => cases d; exact TreeR.le_of_lt (hInt (s k) (TreeN.zero_lt_succ _) hkn)
        have hR : 𝟘 ≤ ground i z (s k) := by
          cases TreeN.compare (s k) n with
          | lt h => exact TreeR.le_of_lt (hInt _ (TreeN.zero_lt_succ _) h)
          | eq h => rwa [h]
          | gt h => exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le h hsn))
        have hsum : 𝟘 < ground i z (s k)+ground i z k := by
          cases k with
          | nil =>
            rw [add_comm]
            exact c109_pos_add hL (hInt _ (TreeN.zero_lt_succ _) hn)
          | cons d k =>
            cases d
            exact c109_pos_add hR (hInt _ (TreeN.zero_lt_succ _) hkn)
        have hpos : 𝟘 < w.1+w.1 := c109_pos_add (TreeR.le_of_lt hr) hr
        rw [hstep] at hsum
        apply c109_pos_of_mul_pos hpos
        rwa [mul_comm]

theorem half_sign (i : Bool) (z : C) : 𝟘 ≤ ground i (half i z) (s o) := by
    unfold CNNA.D2AngleGlobal.ground
    rw [ref_one]
    cases i
    · change 𝟘 ≤ -(-(r86D_upperCandidate z).2)
      rw [neg_neg]
      exact r86D_upperCandidate_im_nonneg z
    · exact r86D_upperCandidate_im_nonneg z

def count : TreeN → TreeN
    | [] => s o
    | _::k => count k+count k

def rootAt (i : Bool) (z : C) : TreeN → C
    | [] => z
    | _::k => half i (rootAt i z k)

theorem count_pos (k : TreeN) : P o (count k) := by
    induction k with
    | nil => exact TreeN.zero_lt_succ _
    | cons h n ih =>
      cases h
      change P o (count n+count n)
      exact TreeN.lt_of_lt_of_le ih (TreeN.le_add _ _)

theorem count_gt_one (k : TreeN) : P (s o) (count (s k)) := by
    change P (s o) (count k+count k)
    exact TreeN.lt_of_le_of_lt (TreeN.succ_le_of_lt (count_pos k)) (TreeN.lt_add_of_pos (count_pos k))

theorem rootAt_spec (i : Bool) (z : C) (hz : G z) (hs : 𝟘 ≤ ground i z (s o)) (k : TreeN) :
        G (rootAt i z k) ∧ 𝟘 ≤ ground i (rootAt i z k) (s o) ∧ ref (rootAt i z k) (count k)=z := by
    induction k with
    | nil => exact ⟨hz,hs,ref_one z⟩
    | cons h n ih =>
      cases h
      change G (half i (rootAt i z n)) ∧ 𝟘 ≤ ground i (half i (rootAt i z n)) (s o) ∧
        ref (half i (rootAt i z n)) (count n+count n)=z
      obtain ⟨hw,he⟩ := half_square i _ ih.1 ih.2.1
      refine ⟨hw,half_sign i _,?_⟩
      rw [half_ref_double _ _ he,ih.2.2]

theorem rootAt_short (i : Bool) (z : C) (hz : G z) (hr : z.1<𝟙) (hs : 𝟘 ≤ ground i z (s o)) (k : TreeN) :
        DirectedShort i (rootAt i z (s k)) (count (s k)) := by
    induction k with
    | nil => exact (half_short_two i z hz hr hs).1
    | cons d n ih =>
      cases d
      let v := rootAt i z (s n)
      let w := half i v
      let m := count (s n)
      obtain ⟨hv,hs',_⟩ := rootAt_spec i z hz hs (s n)
      obtain ⟨hw,he⟩ := half_square i v hv hs'
      have hn : 𝟘 ≤ v.1 := half_re_nonneg i (rootAt i z n)
      have hw' : 𝟘 < w.1 := half_re_pos i v hv hn
      exact double_short i v w hw he hw' m (count_gt_one n) ih.1 ih.2

theorem dyadic_minimum (i : Bool) (z : C) (hz : G z) (hr : z.1<𝟙) (hs : 𝟘 ≤ ground i z (s o))
        (k : TreeN) (v : TreeN → C) (hv : ∀ j, G (v j)) (hend : desired U v (count (s k))=z) :
        let w := rootAt i z (s k)
        G w ∧ ref w (count (s k))=z ∧ chordSum U (fun _ => w) (count (s k)) ≤ chordSum U v (count (s k)) := by
    dsimp only
    have h := rootAt_spec i z hz hs (s k)
    have ha := rootAt_short i z hz hr hs k
    refine ⟨h.1,h.2.2,?_⟩
    exact global_min _ v _ h.1 hv ⟨i,ha.1,ha.2⟩ (hend.trans h.2.2.symm)

theorem dyadic_bank_minimum (i : Bool) (z : C) (hz : G z) (hr : z.1<𝟙) (hs : 𝟘 ≤ ground i z (s o))
        (k : TreeN) (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x : C) (v : TreeN → C)
        (hu : G u) (hv : ∀ j, G (v j)) (hend : desired U v (count (s k))=z) :
        let n := count (s k)
        let w := rootAt i z (s k)
        let t := turns u (fun _ => w)
        let a := turns u v
        CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
        inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n ∧
        (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
          (natR n*baseCost b+cl104A b*(natR n*((𝟙+𝟙) + -((𝟙+𝟙)*w.1))))*D x := by
    dsimp only
    have h := rootAt_spec i z hz hs (s k)
    have ha := rootAt_short i z hz hr hs k
    exact bank_minimum_with_value p c b u x _ v _ hu h.1 hv (Or.inr ⟨i,ha.1,ha.2⟩) (hend.trans h.2.2.symm)

end CNNA.D2AngleDyadic
