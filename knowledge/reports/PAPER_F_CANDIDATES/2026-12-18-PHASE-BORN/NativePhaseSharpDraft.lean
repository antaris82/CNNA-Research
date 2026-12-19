import NativePhaseDurationDraft

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "J" k => Child (r248Arity k)
local notation "T" => omegaRealTwo
local notation "U" => ffPhasePairWord
local notation "D" => ffPhaseMarked
local notation "C" => ffPhaseCos
local notation "M" => ffMCSiblingChart

private theorem sharp_lin (p : N) (k : TreeN) (i j : J k) (t r : F) (x y : H p) :
    U p k i j (A p (S p t x) (S p r y)) =
        A p (S p t (U p k i j x)) (S p r (U p k i j y)) := by
    unfold ffPhasePairWord
    rw [p3ps_word_existing,r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,
        ← p3ps_word_existing,← p3ps_word_existing]

private theorem sharp_read (p : N) (k : TreeN) (i : J k) (t r : F) (x y : H p) :
    D p k i (A p (S p t x) (S p r y)) = t*D p k i x + r*D p k i y := by
    unfold ffPhaseMarked
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]

private theorem sharp_chart (p : N) (k : TreeN) (i j : J k) (hL : NodupL [i,j])
    (t : J k) (ht : InL t [i,j]) (f : (J k) → QStar) :
    D p k t (M p k [i,j] f) = ofQ (inv (r249M k)*(r249P k*f t+ -sumL [i,j] f)) := by
    rw [ffPhaseMarked,← omegaHaarCompletion_reminimize_selfAdjoint,r249_eval_fixed p k [] t,
        omegaHaarCompletion_pair_comm,ff_mc_sibling_chart_gram_read p k _ hL f t ht]

private theorem sharp_mode (p : N) (k : TreeN) (i j : J k) (hL : NodupL [i,j])
    (f : (J k) → QStar) (mode : Bool) (hc : mode = true → sumL [i,j] f = 𝟘) :
    let l := c107SiblingLambda k [i,j] mode
    let v := M p k [i,j] (if mode then f else fun _ => 𝟙)
    ∃ z, P p (r249Base p k) (U p k i j z) = Z p ∧
        ∀ t, D p k t z = (T*(l+ -(l*l)))*D p k t v := by
    let v := M p k [i,j] (if mode then f else fun _ => 𝟙)
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k [i,j] v)
    let c := C k i j mode
    let u := U p k i j
    let l := c107SiblingLambda k [i,j] mode
    let d := T*(l+ -(l*l))
    have hu := ff_ew_sibling_actual_list p k [i,j] hL f mode hc
    have hv : u v = A p (S p c v) (S p T x) := by
        have hh : u v = S p (-(-𝟙)) (A p (S p c v) (S p T x)) := hu.2.2.1
        rwa [neg_neg,omegaHaarCompletion_scale_one] at hh
    have hx : u x = A p (S p (-d) v) (S p c x) := by
        have hh : u x = S p (-(-𝟙)) (A p (S p (-d) v) (S p c x)) := hu.2.2.2
        rwa [neg_neg,omegaHaarCompletion_scale_one] at hh
    have hz : P p (r249Base p k) x = Z p := p3cx_residual_zero_projected p _ _
    refine ⟨A p (S p d v) (S p c x),?_,?_⟩
    · change P p (r249Base p k) (U p k i j _) = Z p
      rw [sharp_lin]
      change P p (r249Base p k) (A p (S p d (u v)) (S p c (u x))) = Z p
      rw [hv,hx]
      simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          hz,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
      apply omegaHaarCompletion_pair_ext p
      intro z
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,
          ← mul_assoc,← mul_assoc,mul_neg,neg_mul,mul_comm c d,add_neg_cancel]
    · intro t
      have hh : D p k t x = 𝟘 := by
          rw [ffPhaseMarked,hz,omegaHaarCompletion_pair_zero_right]
      rw [sharp_read,hh,mul_zero,add_zero]

private theorem sharp_pos (k : TreeN) (i j : J k)
    (hp : TreeN.PathLT (Word.depth [i,j]) (r248Arity k)) (mode : Bool) :
    let l := c107SiblingLambda k [i,j] mode
    𝟘 < T*(l + -(l*l)) := by
    let a := inv (r249P k)
    let w := natCast (K := QStar) (Word.depth [i,j])
    have hP : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hw : (𝟘 : QStar) < w := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hwp : w < r249P k := TOField.natCast_lt hp
    have h1P : (𝟙 : QStar) < r249P k := by
        have ht : (𝟙 : QStar) < w := by
            change (𝟙 : QStar) < natCast (TreeN.one + TreeN.one)
            rw [natCast_add,natCast_one]
            exact TOField.lt_add_of_pos_right TOField.zero_lt_one
        exact TOField.lt_trans ht hwp
    have ha := TOField.inv_pos hP
    have hd : a*r249P k = 𝟙 := inv_mul_cancel' (LocalStar.ne_zero_of_pos hP)
    have ha1 : a < 𝟙 := by
        have hh := TOField.mul_lt_mul_of_pos_left ha h1P
        rw [mul_one,hd] at hh
        exact hh
    have h2 : a*a < 𝟙 := by
        have hh := TOField.mul_lt_mul_of_pos_left ha ha1
        rw [mul_one] at hh
        exact TOField.lt_trans hh ha1
    have hq : ∃ t : QStar, c107SiblingLambda k [i,j] mode = ofQ t ∧ 𝟘 < t ∧ t < 𝟙 := by
        cases mode
        · have hb := TOField.mul_pos (TOField.mul_pos ha ha) ha
          have hw1 := TOField.add_lt_add_right (-w) hwp
          rw [add_neg_cancel] at hw1
          have hw2 := TOField.add_lt_add_right (-w) (TOField.lt_add_of_pos_right (x := r249P k) hw)
          rw [add_assoc,add_neg_cancel,add_zero] at hw2
          have hh := TOField.mul_lt_mul_of_pos_left hb hw2
          rw [mul_assoc (a*a) a (r249P k),hd,mul_one] at hh
          exact ⟨a*a*a*(r249P k+ -w),rfl,TOField.mul_pos hb hw1,TOField.lt_trans hh h2⟩
        · exact ⟨a*a,rfl,TOField.mul_pos ha ha,h2⟩
    obtain ⟨t,ht,ht0,ht1⟩ := hq
    have htl := TOField.mul_lt_mul_of_pos_left ht0 ht1
    rw [mul_one] at htl
    have hz := TOField.add_lt_add_right (-(t*t)) htl
    rw [add_neg_cancel] at hz
    have hT : (𝟘 : F) < T := by
        have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
        rw [zero_add] at hh
        exact TreeR.lt_trans TreeR.zero_lt_one hh
    dsimp only
    rw [ht,← ofQ_mul,← ofQ_neg,← ofQ_add]
    apply TreeR.mul_pos hT
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ hz

private theorem sharp_components (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (hp : TreeN.PathLT (Word.depth [i,j]) (r248Arity k)) :
    ∃ x y, ∃ a b : F, 𝟘 < a ∧ 𝟘 < b ∧
        P p (r249Base p k) (U p k i j x) = Z p ∧ P p (r249Base p k) (U p k i j y) = Z p ∧
        D p k i x = a ∧ D p k j x = a ∧ D p k i y = b ∧ D p k j y = -b := by
    have hL : NodupL [i,j] := ⟨fun hh => Or.elim hh h (fun t => t),fun t => t,True.intro⟩
    let f : (J k) → QStar := fun t => pt i t + -pt j t
    have hi : f i = 𝟙 := by
        unfold f
        rw [pt_self,pt_ne h,neg_zero,add_zero]
    have hj : f j = -𝟙 := by
        unfold f
        rw [pt_self,pt_ne (Ne.symm h),zero_add]
    have hf : sumL [i,j] f = 𝟘 := by
        change f i + (f j + 𝟘) = 𝟘
        rw [hi,hj,add_zero,add_neg_cancel]
    obtain ⟨x,hx,hxx⟩ := sharp_mode p k i j hL f false (by intro ht; cases ht)
    obtain ⟨y,hy,hyy⟩ := sharp_mode p k i j hL f true (fun _ => hf)
    let w := natCast (K := QStar) (Word.depth [i,j])
    have hM : (𝟘 : QStar) < inv (r249M k) := TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))
    have hP : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hwp : w < r249P k := TOField.natCast_lt hp
    have hgap := TOField.add_lt_add_right (-w) hwp
    rw [add_neg_cancel] at hgap
    have hp1 : 𝟘 < ofQ (inv (r249M k)*(r249P k+ -w)) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (TOField.mul_pos hM hgap)
    have hp2 : 𝟘 < ofQ (inv (r249M k)*r249P k) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (TOField.mul_pos hM hP)
    have hw : sumL [i,j] (fun _ => 𝟙) = w := by
        change (𝟙 : QStar) + (𝟙 + 𝟘) = natCast (TreeN.one + TreeN.one)
        rw [natCast_add,natCast_one,add_zero]
    have ii : InL i [i,j] := Or.inl rfl
    have jj : InL j [i,j] := Or.inr (Or.inl rfl)
    simp only [Bool.false_eq_true,ite_false,ite_true] at hxx hyy
    refine ⟨x,y,_,_,TreeR.mul_pos (sharp_pos k i j hp false) hp1,
        TreeR.mul_pos (sharp_pos k i j hp true) hp2,hx,hy,?_,?_,?_,?_⟩
    · rw [hxx,sharp_chart p k i j hL i ii,hw,mul_one]
    · rw [hxx,sharp_chart p k i j hL j jj,hw,mul_one]
    · rw [hyy,sharp_chart p k i j hL i ii,hf,hi,neg_zero,add_zero,mul_one]
    · rw [hyy,sharp_chart p k i j hL j jj,hf,hj,neg_zero,add_zero,mul_neg,
          mul_one,mul_neg,ofQ_neg,mul_neg]

theorem ff_phase_three_dark_attained (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (hp : TreeN.PathLT (Word.depth [i,j]) (r248Arity k)) :
    let u := U p k i j
    ∃ z, D p k i z = 𝟘 ∧ D p k j z ≠ 𝟘 ∧ P p (r249Base p k) (u z) = Z p ∧
        D p k i (u (u z)) = 𝟘 ∧ D p k i (u (u (u z))) ≠ 𝟘 := by
    obtain ⟨x,y,a,b,ha,hb,hx,hy,hix,hjx,hiy,hjy⟩ := sharp_components p k i j h hp
    let z := A p (S p b x) (S p (-a) y)
    let u := U p k i j
    have h0 : D p k i z = 𝟘 := by
        unfold z
        rw [sharp_read,hix,hiy,neg_mul,mul_comm b,add_neg_cancel]
    have hne : D p k j z ≠ 𝟘 := by
        change D p k j (A p (S p b x) (S p (-a) y)) ≠ 𝟘
        rw [sharp_read,hjx,hjy,neg_mul_neg,mul_comm b]
        have hv := TreeR.mul_pos ha hb
        have hh := TreeR.add_lt_add_right (a*b) hv
        rw [zero_add] at hh
        have hu := TreeR.lt_trans hv hh
        intro he
        rw [he] at hu
        exact TreeR.lt_irrefl _ hu
    have hz : P p (r249Base p k) (u z) = Z p := by
        unfold u z
        rw [sharp_lin,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,hx,hy,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    have h1 (t : J k) : D p k t (u z) = 𝟘 := by
        rw [ffPhaseMarked,hz,omegaHaarCompletion_pair_zero_right]
    have h2 := (ff_phase_actual_reentry p k i j h z h0 (h1 i)).2.mpr (h1 j)
    refine ⟨z,h0,hne,hz,h2,?_⟩
    intro h3
    have hh := (ff_phase_actual_four_dark p k i j h z).mp (Or.inl ⟨h0,h1 i,h2,h3⟩) o
    exact hne hh.2

end LocalStar.Rootless
