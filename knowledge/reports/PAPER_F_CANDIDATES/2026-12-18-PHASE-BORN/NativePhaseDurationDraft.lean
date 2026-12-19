import FixedPhaseWitnessDraft

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "J" k => Child (r248Arity k)
local notation "W" => p3psWord
local notation "T" => omegaRealTwo

set_option maxHeartbeats 300000

def ffPhasePairWord (p : N) (k : TreeN) (i j : J k) : H p → H p :=
    W p ([i,j].map (ffMCSibCut p k) ++ [r249Base p k])

def ffPhaseMarked (p : N) (k : TreeN) (i : J k) (y : H p) : F :=
    B p (ffMCSibV p k i) (P p (r249Base p k) y)

def ffPhaseCos (k : TreeN) (i j : J k) (mode : Bool) : F :=
    𝟙 + -(T * c107SiblingLambda k [i,j] mode)

local notation "U" => ffPhasePairWord
local notation "D" => ffPhaseMarked
local notation "C" => ffPhaseCos

private theorem phase_pair_nd (k : TreeN) (i j : J k) (h : i ≠ j) : NodupL [i,j] :=
    ⟨fun hh => Or.elim hh h (fun t => t),fun t => t,True.intro⟩

private theorem phase_pair_isometry (p : N) (L : List OmegaHaarAnchorIndex) (x y : H p) :
    B p (W p L x) (W p L y) = B p x y := by
    induction L generalizing x y with
    | nil => rfl
    | cons a L ih =>
        change B p (W p L (R p a x)) (W p L (R p a y)) = B p x y
        rw [ih,omegaHaarCompletion_reflection_pair]

private theorem phase_inverse_step (l x z : F) :
    (𝟙 + -(T*l))*((𝟙 + -(T*l))*x + T*z) +
        -(T*((-(T*(l + -(l*l))))*x + (𝟙 + -(T*l))*z)) = x := by
    let a := PE.var o
    let b := PE.var (s o)
    let c := PE.var (s (s o))
    let two := PE.one + PE.one
    let d := PE.one + -(two*a)
    exact polyCheck_sound (lookup [l,x,z]) (show polyCheck
        (d*(d*b + two*c) + -(two*((-(two*(a + -(a*a))))*b + d*c))) b = true from by decide +kernel)

theorem ff_phase_mode_rule (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (f : (J k) → QStar) (mode : Bool) (hc : mode = true → sumL [i,j] f = 𝟘) (y : H p) :
    let v := ffMCSiblingChart p k [i,j] (if mode then f else fun _ => 𝟙)
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k [i,j] v)
    let c := C k i j mode
    let u := U p k i j
    B p v (u y) = c*B p v y + -(T*B p x y) ∧
        B p v (u (u y)) + B p v y = T*(c*B p v (u y)) := by
    let v := ffMCSiblingChart p k [i,j] (if mode then f else fun _ => 𝟙)
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k [i,j] v)
    let c := C k i j mode
    let u := U p k i j
    let l := c107SiblingLambda k [i,j] mode
    have hu := ff_ew_sibling_actual_list p k [i,j] (phase_pair_nd k i j h) f mode hc
    have hv : u v = A p (S p c v) (S p T x) := by
        have hh : u v = S p (-(-𝟙)) (A p (S p c v) (S p T x)) := hu.2.2.1
        rwa [neg_neg,omegaHaarCompletion_scale_one] at hh
    have hx : u x = A p (S p (-(T*(l + -(l*l)))) v) (S p c x) := by
        have hh : u x = S p (-(-𝟙)) (A p (S p (-(T*(l + -(l*l)))) v) (S p c x)) :=
            hu.2.2.2
        rwa [neg_neg,omegaHaarCompletion_scale_one] at hh
    have back (z : H p) : B p v z = c*B p v (u z) + T*B p x (u z) := by
        have hh : B p (u v) (u z) = B p v z := phase_pair_isometry p ([i,j].map (ffMCSibCut p k) ++ [r249Base p k]) v z
        rw [hv,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left] at hh
        exact hh.symm
    have aux (z : H p) : B p x z = (-(T*(l + -(l*l))))*B p v (u z) + c*B p x (u z) := by
        have hh : B p (u x) (u z) = B p x z := phase_pair_isometry p ([i,j].map (ffMCSibCut p k) ++ [r249Base p k]) x z
        rw [hx,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left] at hh
        exact hh.symm
    have next (z : H p) : B p v (u z) = c*B p v z + -(T*B p x z) := by
        rw [back z,aux z]
        exact (phase_inverse_step l (B p v (u z)) (B p x (u z))).symm
    change B p v (u y) = _ ∧ B p v (u (u y)) + B p v y = T*(c*B p v (u y))
    refine ⟨next y,?_⟩
    rw [next (u y),back y,add_add_add_comm,neg_add_cancel,add_zero,omegaRealTwo_mul_eq_add]

private theorem phase_marked_pair (p : N) (k : TreeN) (i : J k) (y : H p) :
    D p k i y = B p (ffMCSibV p k i) y := by
    rw [ffPhaseMarked,← omegaHaarCompletion_reminimize_selfAdjoint,r249_eval_fixed p k [] i]

private theorem phase_marked_chart (p : N) (k : TreeN) (i j : J k) (f : (J k) → QStar) (z : H p) :
    B p (ffMCSiblingChart p k [i,j] f) z = ofQ (f i)*D p k i z + ofQ (f j)*D p k j z := by
    change B p (A p (S p (ofQ (f i)) (ffMCSibV p k i))
        (A p (S p (ofQ (f j)) (ffMCSibV p k j)) (omegaHaarCompletion_zero p))) z = _
    rw [omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        phase_marked_pair,phase_marked_pair]

theorem ff_phase_sum_difference (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (y : H p) :
    let u := U p k i j
    let f := fun z => D p k i z + D p k j z
    let g := fun z => D p k i z + -D p k j z
    f (u (u y)) + f y = T*(C k i j false*f (u y)) ∧
        g (u (u y)) + g y = T*(C k i j true*g (u y)) := by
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
    have hh := (ff_phase_mode_rule p k i j h f false (by intro ht; cases ht) y).2
    have ht := (ff_phase_mode_rule p k i j h f true (fun _ => hf) y).2
    simp only [Bool.false_eq_true,ite_false,ite_true,phase_marked_chart,hi,hj,
        ofQ_neg,ofQ_one,one_mul,neg_mul] at hh ht
    exact ⟨hh,ht⟩

private theorem phase_two_ne : (T : F) ≠ 𝟘 := by
    intro h
    have hh := r165Two_half
    rw [h,zero_mul] at hh
    exact TreeR.zero_ne_one hh

def ffPhaseCross (k : TreeN) : F :=
    let a := ofQ (inv (r249P k))
    T*(T*((a*a)*a))

theorem ff_phase_cross_pos (k : TreeN) : 𝟘 < ffPhaseCross k := by
    have ht : (𝟘 : F) < T := by
        have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
        rw [zero_add] at h
        exact TreeR.lt_trans TreeR.zero_lt_one h
    have hp : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have ha : 𝟘 < ofQ (inv (r249P k)) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (TOField.inv_pos hp)
    exact TreeR.mul_pos ht (TreeR.mul_pos ht (TreeR.mul_pos (TreeR.mul_pos ha ha) ha))

theorem ff_phase_cos_split (k : TreeN) (i j : J k) :
    C k i j false + -C k i j true = ffPhaseCross k := by
    let a := inv (r249P k)
    have ha : a*r249P k = 𝟙 := inv_mul_cancel' (omegaNoteArity_ne_zero (TreeN.succ k))
    have hc : c107SiblingLambda k [i,j] false =
        ofQ (a*a + -((a*a)*a*(𝟙+𝟙))) := by
        change ofQ (((a*a)*a)*(r249P k + -natCast (K := QStar) (TreeN.one + TreeN.one))) = _
        rw [natCast_add,natCast_one,left_distrib,mul_assoc (a*a) a (r249P k),ha,mul_one,mul_neg]
    have hd : c107SiblingLambda k [i,j] true = ofQ (a*a) := rfl
    unfold ffPhaseCos
    rw [hc,hd,ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_mul,ofQ_add,ofQ_one]
    change (𝟙 + -(T*((ofQ a*ofQ a) + -((ofQ a*ofQ a)*ofQ a*T)))) +
        -(𝟙 + -(T*(ofQ a*ofQ a))) = T*(T*((ofQ a*ofQ a)*ofQ a))
    let l := PE.var o
    let t := PE.var (s o)
    exact polyCheck_sound (lookup [ofQ a,T]) (show polyCheck
        ((PE.one + -(t*((l*l) + -((l*l)*l*t)))) + -(PE.one + -(t*(l*l))))
        (t*(t*((l*l)*l))) = true from by decide +kernel)

private theorem phase_solve (a b c d u v : F)
    (hp : a+b = T*(c*(u+v))) (hm : a+ -b = T*(d*(u+ -v))) :
    a = (c+d)*u + (c+ -d)*v ∧ b = (c+d)*v + (c+ -d)*u := by
    constructor
    · apply TreeR.mul_left_cancel_of_ne phase_two_ne
      rw [omegaRealTwo_mul_eq_add a]
      have h : a+a = (a+b)+(a+ -b) := by rw [add_add_add_comm a b,add_neg_cancel,add_zero]
      rw [h,hp,hm,← left_distrib]
      apply congrArg (fun z => T*z)
      rw [left_distrib,left_distrib,right_distrib,right_distrib,neg_mul,mul_neg,add_add_add_comm]
    · apply TreeR.mul_left_cancel_of_ne phase_two_ne
      rw [omegaRealTwo_mul_eq_add b]
      have h : b+b = (a+b)+ -(a+ -b) := by
          rw [neg_add,neg_neg,add_add_add_comm a b,add_neg_cancel,zero_add]
      rw [h,hp,hm,← mul_neg,← left_distrib]
      apply congrArg (fun z => T*z)
      rw [left_distrib,left_distrib,neg_add,mul_neg,neg_neg,right_distrib,right_distrib,
          neg_mul,add_add_add_comm,add_comm (c*u+ -(d*u))]

theorem ff_phase_marked_recurrence (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (y : H p) :
    let u := U p k i j
    let c := C k i j false + C k i j true
    let d := ffPhaseCross k
    D p k i (u (u y)) + D p k i y = c*D p k i (u y) + d*D p k j (u y) ∧
        D p k j (u (u y)) + D p k j y = c*D p k j (u y) + d*D p k i (u y) := by
    obtain ⟨hp,hm⟩ := ff_phase_sum_difference p k i j h y
    dsimp only at hp hm ⊢
    rw [add_add_add_comm] at hp
    rw [add_add_add_comm,← neg_add] at hm
    rw [← ff_phase_cos_split k i j]
    exact phase_solve _ _ _ _ _ _ hp hm

def FFPhaseLaw (p : N) (u : H p → H p) (a b : H p → F) (c d : F) : Prop :=
    ∀ z, a (u (u z)) + a z = c*a (u z) + d*b (u z)

theorem ff_phase_reentry (p : N) (u : H p → H p) (a b : H p → F) (c d : F)
    (hu : FFPhaseLaw p u a b c d) (z : H p) (h0 : a z = 𝟘) (h1 : a (u z) = 𝟘) :
    a (u (u z)) = d*b (u z) := by
    have hh := hu z
    rwa [h0,h1,add_zero,mul_zero,zero_add] at hh

theorem ff_phase_triple_dark (p : N) (u : H p → H p) (a b : H p → F) (c d : F)
    (hu : FFPhaseLaw p u a b c d) (hd : 𝟘 < d) (z : H p)
    (h0 : a z = 𝟘) (h1 : a (u z) = 𝟘) (h2 : a (u (u z)) = 𝟘) :
    b (u z) = 𝟘 := by
    have hne : d ≠ 𝟘 := by
        intro he
        rw [he] at hd
        exact TreeR.lt_irrefl _ hd
    exact TreeR.eq_zero_of_mul_eq_zero_of_ne hne
        ((ff_phase_reentry p u a b c d hu z h0 h1).symm.trans h2)

theorem ff_phase_four_dark (p : N) (u : H p → H p) (a b : H p → F) (c d : F)
    (ha : FFPhaseLaw p u a b c d) (hb : FFPhaseLaw p u b a c d) (hd : 𝟘 < d)
    (z : H p) (h0 : a z = 𝟘) (h1 : a (u z) = 𝟘) (h2 : a (u (u z)) = 𝟘)
    (h3 : a (u (u (u z))) = 𝟘) :
    ∀ n : TreeN, a (c107Iter u n z) = 𝟘 ∧ b (c107Iter u n z) = 𝟘 := by
    have hb1 := ff_phase_triple_dark p u a b c d ha hd z h0 h1 h2
    have hb2 := ff_phase_triple_dark p u a b c d ha hd (u z) h1 h2 h3
    have hb0 := hb z
    rw [hb1,hb2,h1,zero_add,mul_zero,mul_zero,zero_add] at hb0
    have hh (n : TreeN) :
        let v := c107Iter u n z
        (a v = 𝟘 ∧ b v = 𝟘) ∧ (a (u v) = 𝟘 ∧ b (u v) = 𝟘) := by
        induction n with
        | nil => exact ⟨⟨h0,hb0⟩,h1,hb1⟩
        | cons h n ih =>
            cases h
            let v := c107Iter u n z
            change (a (u v) = 𝟘 ∧ b (u v) = 𝟘) ∧ (a (u (u v)) = 𝟘 ∧ b (u (u v)) = 𝟘)
            have hA := ff_phase_reentry p u a b c d ha v ih.1.1 ih.2.1
            have hB := ff_phase_reentry p u b a c d hb v ih.1.2 ih.2.2
            rw [show b (u v) = 𝟘 from ih.2.2,mul_zero] at hA
            rw [show a (u v) = 𝟘 from ih.2.1,mul_zero] at hB
            exact ⟨ih.2,hA,hB⟩
    exact fun n => (hh n).1

def FFPhaseFourZero (p : N) (u : H p → H p) (a : H p → F) (z : H p) : Prop :=
    a z = 𝟘 ∧ a (u z) = 𝟘 ∧ a (u (u z)) = 𝟘 ∧ a (u (u (u z))) = 𝟘

theorem ff_phase_actual_four_dark (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (z : H p) :
    let u := U p k i j
    let a := D p k i
    let b := D p k j
    (FFPhaseFourZero p u a z ∨ FFPhaseFourZero p u b z) ↔
        ∀ n : TreeN, a (c107Iter u n z) = 𝟘 ∧ b (c107Iter u n z) = 𝟘 := by
    let u := U p k i j
    let a := D p k i
    let b := D p k j
    let c := C k i j false + C k i j true
    let d := ffPhaseCross k
    have ha : FFPhaseLaw p u a b c d := fun v => (ff_phase_marked_recurrence p k i j h v).1
    have hb : FFPhaseLaw p u b a c d := fun v => (ff_phase_marked_recurrence p k i j h v).2
    constructor
    · rintro (⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩)
      · exact ff_phase_four_dark p u a b c d ha hb (ff_phase_cross_pos k) z h0 h1 h2 h3
      · intro n
        exact (ff_phase_four_dark p u b a c d hb ha (ff_phase_cross_pos k) z h0 h1 h2 h3 n).symm
    · intro hz
      exact Or.inl ⟨(hz o).1,(hz (s o)).1,(hz (s (s o))).1,(hz (s (s (s o)))).1⟩

theorem ff_phase_actual_reentry (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (z : H p)
    (h0 : D p k i z = 𝟘) (h1 : D p k i (U p k i j z) = 𝟘) :
    let u := U p k i j
    D p k i (u (u z)) = ffPhaseCross k*D p k j (u z) ∧
        (D p k i (u (u z)) = 𝟘 ↔ D p k j (u z) = 𝟘) := by
    have hh := (ff_phase_marked_recurrence p k i j h z).1
    dsimp only at hh ⊢
    rw [h0,h1,add_zero,mul_zero,zero_add] at hh
    refine ⟨hh,?_⟩
    rw [hh]
    have hn : ffPhaseCross k ≠ 𝟘 := by
        intro he
        have hp := ff_phase_cross_pos k
        rw [he] at hp
        exact TreeR.lt_irrefl _ hp
    exact ⟨TreeR.eq_zero_of_mul_eq_zero_of_ne hn,fun h2 => by rw [h2,mul_zero]⟩

end LocalStar.Rootless
