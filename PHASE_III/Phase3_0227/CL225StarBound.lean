import Phase3_0221.CL219StarResonance

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.StarBound
open StarCompression SComplex
open StarResonance (childMirror child_read child_self child_orthogonal)

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => r249Base
local notation "J" k => Child (r248Arity k)
local notation "R" => omegaHaarCompletion_reflection
local notation "t" => omegaRealTwo

def delta (k m : TreeN) : F := ofQ (gain k m) * (𝟙 + -ofQ (gain k m))

def up (p : N) (k m : TreeN) (x : H p) : H p :=
    P p (Q p k) (star p k m (D p x (P p (Q p k) x)))

def down (p : N) (k m : TreeN) (x : H p) : H p :=
    let y := star p k m (P p (Q p k) x)
    D p y (P p (Q p k) y)

theorem residual (p : N) (k : TreeN) (x : H p) :
    P p (Q p k) (D p x (P p (Q p k) x)) = Z p := by
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem up_pair (p : N) (k m : TreeN) (x y : H p) :
    B p (up p k m x) y = B p x (down p k m y) := by
    unfold up down
    rw [omegaHaarCompletion_reminimize_selfAdjoint,star_pair,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint]
    exact (omegaHaarCompletion_pair_difference_right _ _ _ _).symm

theorem down_pair (p : N) (k m : TreeN) (x y : H p) :
    B p (down p k m x) y = B p x (up p k m y) := by
    rw [omegaHaarCompletion_pair_comm,← up_pair,omegaHaarCompletion_pair_comm]

theorem orthogonal (p : N) (k m : TreeN) (x y : H p) :
    B p (up p k m x) (down p k m y) = 𝟘 := by
    unfold up
    rw [omegaHaarCompletion_reminimize_selfAdjoint,
      show P p (Q p k) (down p k m y) = Z p from residual p k _,
      omegaHaarCompletion_pair_zero_right]

theorem up_down_visible (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : (J k) → F) :
    up p k m (down p k m (visible p k f)) = S p (delta k m) (visible p k f) := by
    have hz : P p (Q p k) (down p k m (visible p k f)) = Z p := residual p k _
    apply omegaHaarCompletion_pair_ext p
    intro x
    unfold up
    rw [hz,← omegaHaarCompletion_reminimize_selfAdjoint,← star_pair,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    unfold down
    dsimp only
    rw [visible_fixed,compression p k m hkm,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,star_pair,star_idem,star_pair,
        omegaHaarCompletion_reminimize_selfAdjoint,compression p k m hkm,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    unfold delta
    rw [left_distrib,mul_one,mul_neg,right_distrib,neg_mul,mul_assoc]

theorem up_down_up (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (x : H p) :
    up p k m (down p k m (up p k m x)) = S p (delta k m) (up p k m x) := by
    obtain ⟨f,hf⟩ := crossing_span p k m hkm _ (residual p k x)
    change up p k m x = visible p k f at hf
    rw [hf,up_down_visible p k m (TreeN.le_of_lt hkm)]

theorem down_up_down (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (x : H p) :
    down p k m (up p k m (down p k m x)) = S p (delta k m) (down p k m x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [← up_pair,← down_pair,← up_pair,up_down_up p k m hkm,
        omegaHaarCompletion_pair_scale_left,up_pair,omegaHaarCompletion_pair_scale_right]

def active (p : N) (k m : TreeN) (x : H p) : H p :=
    A p (up p k m (down p k m x)) (down p k m (up p k m x))

def skew (p : N) (k m : TreeN) (x : H p) : H p :=
    D p (up p k m x) (down p k m x)

theorem skew_square (p : N) (k m : TreeN) (x : H p) :
    B p (skew p k m x) (skew p k m x) = B p x (active p k m x) := by
    unfold skew active
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,orthogonal,
        omegaHaarCompletion_pair_comm _ (down _ _ _ _) (up _ _ _ _),
        orthogonal,neg_zero,add_zero,zero_add,neg_neg,omegaHaarCompletion_pair_add_right,
        up_pair,down_pair,add_comm]

theorem active_square (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (x : H p) :
    B p (active p k m x) (active p k m x) = delta k m * B p x (active p k m x) := by
    unfold active
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,orthogonal,
        omegaHaarCompletion_pair_comm _ (down _ _ _ _) (up _ _ _ _),
        orthogonal,add_zero,zero_add,omegaHaarCompletion_pair_add_right,
        up_pair,down_pair p k m (up p k m x),
        down_up_down p k m hkm,up_down_up p k m hkm,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,down_pair p k m x,up_pair p k m x,left_distrib]

theorem delta_pos (k m : TreeN) (hkm : TreeN.PathLT k m) : 𝟘 < delta k m := by
    obtain ⟨hl,hu⟩ := strict_gain k m hkm
    have hc := TOField.add_lt_add_left (-(gain k m)) hu
    rw [neg_add_cancel,add_comm] at hc
    unfold delta
    rw [← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos hl hc)

theorem bessel (p : N) (x y : H p) (d : F) (hd : 𝟘 < d)
    (hy : B p y y = d * B p x y) : B p x y ≤ d * B p x x := by
    have h := omegaHaarCompletion_pair_nonneg p (D p y (S p d x))
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p y x,hy,add_neg_cancel,zero_add,
        ← mul_neg,neg_sub_eq] at h
    apply TreeR.le_of_not_lt
    intro ht
    have hlt := TreeR.add_lt_add_right (-(B p x y)) ht
    rw [add_neg_cancel] at hlt
    have hf := TreeR.mul_lt_mul_of_pos_left hd hlt
    rw [mul_zero] at hf
    exact TreeR.not_lt_of_le h hf

theorem skew_bound (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (x : H p) :
    B p (skew p k m x) (skew p k m x) ≤ delta k m * B p x x := by
    rw [skew_square]
    exact bessel p _ _ _ (delta_pos k m hkm) (active_square p k m hkm x)

theorem mirror_twice (p : N) (k m : TreeN) (x : H p) :
    childMirror p k m (childMirror p k m x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [← child_self,child_orthogonal]

theorem turn_pair (p : N) (k m : TreeN) (x y : H p) :
    B p (turn p k m x) (turn p k m y) = B p x y := by
    change B p (R p (Q p k) (childMirror p k m x)) (R p (Q p k) (childMirror p k m y)) = _
    rw [omegaHaarCompletion_reflection_pair,child_orthogonal]

def reverseTurn (p : N) (k m : TreeN) (x : H p) : H p :=
    childMirror p k m (R p (Q p k) x)

theorem turn_reverse (p : N) (k m : TreeN) (x : H p) :
    turn p k m (reverseTurn p k m x) = x := by
    change R p (Q p k) (childMirror p k m (childMirror p k m (R p (Q p k) x))) = x
    rw [mirror_twice,omegaHaarCompletion_reflection_involution]

theorem skew_read (p : N) (k m : TreeN) (x y : H p) :
    B p y (skew p k m x) =
        B p y (P p (Q p k) (star p k m x)) + - B p y (star p k m (P p (Q p k) x)) := by
    unfold skew up down
    dsimp only
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        ← omegaHaarCompletion_reminimize_selfAdjoint,← star_pair,
        omegaHaarCompletion_pair_difference_right,star_pair,star_pair,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
        CRing.add_sub_add_right]

theorem turn_gap (p : N) (k m : TreeN) (x : H p) :
    D p (turn p k m x) (reverseTurn p k m x) = S p (t*t) (skew p k m x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    change B p y (D p (R p (Q p k) (childMirror p k m x)) (childMirror p k m (R p (Q p k) x))) = _
    rw [omegaHaarCompletion_pair_scale_right,skew_read,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
        ← omegaHaarCompletion_reminimize_selfAdjoint,child_read,child_read,child_read,
        ← star_pair p k m y (R _ _ _),omegaHaarCompletion_pair_reflection_right,
        omegaHaarCompletion_pair_reflection_right,star_pair,star_pair,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]
    rw [left_distrib,mul_neg,left_distrib,mul_neg,neg_add,neg_neg,
        neg_add (t * B p y (P p (Q p k) x)),neg_neg,
        add_assoc (t * (t * B p y (P p (Q p k) (star p k m x)))),
        add_assoc (t * (t * B p y (star p k m (P p (Q p k) x)))),
        add_left_comm (-(t * B p y (star p k m x))),CRing.add_sub_add_right,
        left_distrib,mul_neg,mul_assoc,mul_assoc]

def displacement (p : N) (k m : TreeN) (x : H p) : H p :=
    D p (turn p k m (turn p k m x)) x

def factor (k m : TreeN) : F := ((t*t)*(t*t)) * delta k m

theorem turn_distance (p : N) (k m : TreeN) (x y : H p) :
    B p (D p (turn p k m x) (turn p k m y)) (D p (turn p k m x) (turn p k m y)) =
    B p (D p x y) (D p x y) := by
    simp only [omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,turn_pair]

theorem displacement_square (p : N) (k m : TreeN) (x : H p) :
    B p (displacement p k m x) (displacement p k m x) =
        ((t*t)*(t*t)) * B p x (active p k m x) := by
    have h := turn_distance p k m (turn p k m x) (reverseTurn p k m x)
    rw [turn_reverse,turn_gap,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,← mul_assoc,skew_square] at h
    exact h

theorem full_bound (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (x : H p) :
    omegaHaarCompletion_energy p (displacement p k m x) ≤
        factor k m * omegaHaarCompletion_energy p x := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,displacement_square,
        factor,mul_assoc ((t*t)*(t*t)) (delta k m)]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (t*t))
        (bessel p _ _ _ (delta_pos k m hkm) (active_square p k m hkm x))

theorem down_visible_zero (p : N) (k m : TreeN) (f : (J k) → F) :
    down p k m (up p k m (visible p k f)) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [← up_pair,← down_pair,← visible_fixed p k f,
        ← omegaHaarCompletion_reminimize_selfAdjoint,
        show P p (Q p k) (down p k m (up p k m x)) = Z p from residual p k _,
        omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

theorem active_visible (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) :
    active p k m (visible p k f) = S p (delta k m) (visible p k f) := by
    rw [active,up_down_visible p k m hkm,down_visible_zero,omegaHaarCompletion_add_zero]

theorem visible_exact (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) :
    omegaHaarCompletion_energy p (displacement p k m (visible p k f)) =
        factor k m * omegaHaarCompletion_energy p (visible p k f) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        displacement_square,active_visible p k m hkm,omegaHaarCompletion_pair_scale_right,
        factor,mul_assoc ((t*t)*(t*t)) (delta k m)]

theorem unit_visible (p : N) (k : TreeN) :
    ∃ f : (J k) → F, B p (visible p k f) (visible p k f) = 𝟙 := by
    let j : J k := Child.first (TreeN.zero_lt_succ _)
    let f : (J k) → F := fun i => ofQ (pt j i)
    have hv : visible p k f = ffMCSibV p k j := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        unfold visible f
        rw [p3b_finite_linear_sum_pair,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j)]
    refine ⟨f,?_⟩
    rw [hv]
    exact r249_eval_unit p k [] j

theorem sharp (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) :
    ∃ x : H p, omegaHaarCompletion_energy p x = 𝟙 ∧
        omegaHaarCompletion_energy p (displacement p k m x) = factor k m := by
    obtain ⟨f,hf⟩ := unit_visible p k
    rw [omegaHaarCompletion_pair_self] at hf
    refine ⟨visible p k f,hf,?_⟩
    rw [visible_exact p k m (TreeN.le_of_lt hkm),hf,mul_one]

theorem delta_lt (k m : TreeN) (hkm : TreeN.PathLT k m) : delta k m < ofQ (inv (r249P k)) := by
    obtain ⟨hl,hu⟩ := gain_bound k m hkm
    have hc := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg hl)
    rw [neg_zero,add_zero] at hc
    have hd := TOField.mul_lt_mul_of_pos_left hl hc
    rw [mul_one] at hd
    unfold delta
    rw [← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_mul]
    exact ofQ_lt_ofQ (TOField.lt_trans hd hu)

open StarStride VisibleStride
local notation "s" => TreeN.succ

def rate (k m : TreeN) : F := t*slope (ofQ (gain k m))

def weight (k m n : TreeN) : F := (coeffPair (rate k m) n).1*t

def leakage (k m n : TreeN) : F := (weight k m n * weight k m n)*delta k m

theorem scalar_step (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : (J k) → F) (c : F) :
    S p t (P p (Q p k) (turn p k m (S p c (visible p k f)))) =
      S p (rate k m * c) (visible p k f) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    unfold turn
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_reminimize_reflection,
        omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,visible_fixed,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,← omegaHaarCompletion_reminimize_selfAdjoint,← star_pair,
        omegaHaarCompletion_pair_scale_right,star_pair,omegaHaarCompletion_reminimize_selfAdjoint,
        compression p k m hkm,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    unfold rate slope
    rw [mul_left_comm c,mul_assoc t (t*ofQ (gain k m) + -𝟙),right_distrib,neg_mul,
        one_mul,mul_assoc,mul_assoc,right_distrib,neg_mul,mul_assoc,mul_assoc]

theorem hidden_pair (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (x : H p) (hx : P p (Q p k) x = Z p) (f : (J k) → F)
    (hf : P p (Q p k) (star p k m x) = visible p k f) (n : TreeN) :
    P p (Q p k) (orbit p k m n x) = S p (weight k m n) (visible p k f) ∧
    P p (Q p k) (orbit p k m (s n) x) = S p (weight k m (s n)) (visible p k f) := by
    induction n with
    | nil =>
      change P p (Q p k) x = S p (𝟘*t) (visible p k f) ∧
        P p (Q p k) (turn p k m x) = S p (𝟙*t) (visible p k f)
      constructor
      · rw [hx,zero_mul,omegaHaarCompletion_scale_zero]
      · unfold turn
        rw [omegaHaarCompletion_reminimize_reflection,omegaHaarCompletion_reminimize_difference,
          omegaHaarCompletion_reminimize_scale,hf,hx,one_mul]
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
          neg_zero,add_zero]
    | cons i n ih =>
      cases i
      refine ⟨ih.2,?_⟩
      change P p (Q p k) (turn p k m (turn p k m (orbit p k m n x))) =
        S p ((rate k m * (coeffPair (rate k m) n).2 + -(coeffPair (rate k m) n).1)*t)
          (visible p k f)
      have h := ih.2
      change P p (Q p k) (turn p k m (orbit p k m n x)) =
        S p ((coeffPair (rate k m) n).2*t) (visible p k f) at h
      rw [StarResonance.read_recurrence,h,ih.1,scalar_step p k m hkm]
      apply omegaHaarCompletion_pair_ext p
      intro u
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
          right_distrib,neg_mul,mul_assoc (rate k m) _ t,right_distrib,neg_mul]
      rfl

theorem hidden_exact (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) (n : TreeN) :
    P p (Q p k) (orbit p k m n x) = S p (weight k m n) (P p (Q p k) (star p k m x)) := by
    obtain ⟨f,hf⟩ := crossing_span p k m hkm x hx
    rw [hf]
    exact (hidden_pair p k m (TreeN.le_of_lt hkm) x hx f hf n).1

theorem hidden_bound (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (x : H p) (hx : P p (Q p k) x = Z p) (n : TreeN) :
    omegaHaarCompletion_energy p (P p (Q p k) (orbit p k m n x)) ≤
        leakage k m n * omegaHaarCompletion_energy p x := by
    have hc : skew p k m x = P p (Q p k) (star p k m x) := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [skew_read,hx,← star_pair,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    rw [hidden_exact p k m hkm x hx,← hc,← omegaHaarCompletion_pair_self,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,← mul_assoc,leakage,
        mul_assoc (weight k m n * weight k m n)]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) (skew_bound p k m hkm x)

theorem normalized_crossing (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F) :
    let y := P p (Q p k) (star p k m (transfer p k m f))
    B p y y = delta k m * B p (visible p k f) (visible p k f) := by
    dsimp only
    rw [star_transfer,omegaHaarCompletion_reminimize_scale,compression p k m (TreeN.le_of_lt hkm),
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right]
    have hr : normalizer k m * (ofQ (gain k m) + -𝟙) * ofQ (gain k m) =
        -(normalizer k m * delta k m) := by
        unfold delta
        rw [mul_assoc,mul_comm (ofQ (gain k m) + -𝟙),← mul_neg,← mul_neg,neg_add,neg_neg,add_comm]
    have hn : (normalizer k m * normalizer k m)*delta k m = 𝟙 := normalizes k m hkm
    rw [hr,← mul_assoc,neg_mul,mul_neg,neg_neg,
        mul_assoc (normalizer k m) (delta k m),mul_left_comm (delta k m),
        ← mul_assoc,← mul_assoc,hn,one_mul]

theorem hidden_sharp (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) :
    ∃ x : H p, P p (Q p k) x = Z p ∧ omegaHaarCompletion_energy p x = 𝟙 ∧
        ∀ n, omegaHaarCompletion_energy p (P p (Q p k) (orbit p k m n x)) = leakage k m n := by
    obtain ⟨f,hf⟩ := unit_visible p k
    have hx := transfer_zero p k m hkm f
    refine ⟨transfer p k m f,hx,?_,?_⟩
    · rw [← omegaHaarCompletion_pair_self,transfer_isometry p k m hkm,hf]
    · intro n
      rw [hidden_exact p k m hkm _ hx,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        normalized_crossing p k m hkm,hf,mul_one,← mul_assoc]
      rfl

theorem leakage_succ (k m n : TreeN) :
    leakage k m (s n) = ((coeff (rate k m) n * t) * (coeff (rate k m) n * t)) * delta k m := rfl

theorem orbit_difference (p : N) (k m n : TreeN) (x y : H p) :
    orbit p k m n (D p x y) = D p (orbit p k m n x) (orbit p k m n y) := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      cases c
      change turn p k m (orbit p k m n (D p x y)) =
        D p (turn p k m (orbit p k m n x)) (turn p k m (orbit p k m n y))
      rw [ih,StarResonance.turn_difference]

theorem prediction_bound (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (x : H p) (n : TreeN) :
    omegaHaarCompletion_energy p
      (D p (P p (Q p k) (orbit p k m n x))
           (P p (Q p k) (orbit p k m n (P p (Q p k) x)))) ≤
        leakage k m n * omegaHaarCompletion_energy p (D p x (P p (Q p k) x)) := by
    have h := hidden_bound p k m hkm _ (residual p k x) n
    rw [orbit_difference,omegaHaarCompletion_reminimize_difference] at h
    exact h

end LocalStar.Rootless.StarBound
