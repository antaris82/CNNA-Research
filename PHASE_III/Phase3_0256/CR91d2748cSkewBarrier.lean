import Phase3_0256.CR91d2748cNormBarrier
import Phase3_0212.CR19b74LateralNonfinite

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation

namespace CNNA.SkewBarrier

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "Q" => r73HaarSqDist
local notation "C" => r173RotationCoord
local notation "I" => r173RotationOne
local notation "J" => ((𝟘,𝟙) : C)
local notation "Sum" => SComplex.sumRL
local notation "L" => p3gPrefix
local notation "E" => r181ResponseEval
local notation "R" => R181ResponseExpr
local notation "T" => omegaRealTwo
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports)
local notation "W" => write p c
local notation "X" => fun i => W i I
local notation "Y" => fun i => W i J

theorem upper (a b : K) : T * (a*b) ≤ a*a + b*b := by
    have hu := omegaRealYoung_lower 𝟙 𝟙 (-a) b (TreeR.le_of_lt TreeR.zero_lt_one) (one_mul _)
    rw [one_mul,one_mul,neg_mul_neg,neg_mul,mul_neg] at hu
    have he := TreeR.add_le_add_right (T * (a*b)) hu
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at he
    exact he

theorem band (a : K) (f : V p → V p) (h : Cl104Small p f) :
    ∃ M : K, ∀ n : TreeN, Sum (L n) (fun i => T * (a * B p (f ((X) i)) ((Y) i))) ≤ M := by
    induction h with
    | zero =>
        refine ⟨𝟘,fun n => ?_⟩
        rw [SComplex.sumRL_eq_zero]
        · exact TreeR.le_refl _
        · intro i _
          rw [omegaHaarCompletion_pair_zero_left,mul_zero,mul_zero]
    | line u v =>
        let z := S p a u
        refine ⟨B p z z + B p v v,fun n => ?_⟩
        have hx := NormBarrier.bessel p (X) (fun _ _ h' => cross_time p c h' I I)
            𝟙 TreeR.zero_lt_one (NormBarrier.pulse_unit p c) z n
        have hy := NormBarrier.bessel p (Y) (fun _ _ h' => cross_time p c h' J J)
            𝟙 TreeR.zero_lt_one (fun i => by rw [gram,zero_mul,one_mul,zero_add]) v n
        rw [one_mul] at hx hy
        refine TreeR.le_trans ?_ (TreeR.add_le_add hx hy)
        rw [← SComplex.sumRL_add]
        apply SComplex.sumRL_le
        intro i _
        have hh := upper (B p z ((X) i)) (B p v ((Y) i))
        unfold z at hh
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm p u,mul_assoc] at hh
        unfold z
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
          omegaHaarCompletion_pair_comm p u]
        exact hh
    | sum _ _ ih ig =>
        obtain ⟨u,hu⟩ := ih
        obtain ⟨v,hv⟩ := ig
        refine ⟨u+v,fun n => ?_⟩
        simp only [omegaHaarCompletion_pair_add_left,left_distrib,SComplex.sumRL_add]
        exact TreeR.add_le_add (hu n) (hv n)

theorem balance (x b d : K) :
    x + -b + (-b + d) + T * b = x + d := by
    rw [omegaRealTwo,right_distrib,one_mul,add_add_add_comm (x + -b) _ b b,
        add_assoc x,neg_add_cancel,add_zero,add_right_comm (-b),neg_add_cancel,zero_add]

theorem tangent (x y z : V p) (h : B p y z = 𝟘) :
    Q p x (A p y z) + T * B p x z = Q p x y + B p z z := by
    have he : D p (A p y z) y = z := by
        apply omegaHaarCompletion_pair_ext
        intro u
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_right_comm,add_neg_cancel,zero_add]
    rw [← NormBarrier.shift_metric p x (A p y z) y,he,NormBarrier.metric,
        omegaHaarCompletion_pair_difference_left p x y z,h,neg_zero,add_zero,balance]
    rw [r73HaarSqDist,omegaHaarCompletion_pair_self]

theorem combine (i : TreeN) (q : C) :
    W i q = A p (S p q.1 ((X) i)) (S p q.2 ((Y) i)) := by
    apply omegaHaarCompletion_pair_ext
    intro x
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p x (W _ _),read_pair,r173RotationOne,one_mul,
        zero_mul,zero_add,add_zero]

theorem left_error (x : V p) (i : TreeN) (q : C) :
    Q p x (W i q) + T * (q.2 * B p x ((Y) i)) =
    Q p x (S p q.1 ((X) i)) + q.2*q.2 := by
    have hh := tangent p x (S p q.1 ((X) i)) (S p q.2 ((Y) i))
        (by rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
                gram,r173RotationOne,one_mul,zero_mul,add_zero,mul_zero,mul_zero])
    rw [← combine p c i q,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,gram,zero_mul,one_mul,zero_add,mul_one] at hh
    exact hh

theorem right_error (x : V p) (i : TreeN) (q : C) :
    Q p x (W i (-q.2,q.1)) + T * -(q.2 * B p x ((X) i)) =
    Q p x (S p q.1 ((Y) i)) + q.2*q.2 := by
    have he := combine p c i (-q.2,q.1)
    rw [omegaHaarCompletion_add_comm] at he
    have hh := tangent p x (S p q.1 ((Y) i)) (S p (-q.2) ((X) i))
        (by rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
                gram,r173RotationOne,one_mul,zero_mul,add_zero,mul_zero,mul_zero])
    rw [← he,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,NormBarrier.pulse_unit,mul_one,neg_mul_neg,neg_mul] at hh
    exact hh

def skew (f : R) (x : V p) := D p (E p f x) (E p (r181ResponseStar f) x)

def cost (f : R) (q : C) (i : TreeN) :=
    Q p (E p f ((X) i)) (W i q) + Q p (E p f ((Y) i)) (W i (-q.2,q.1))

def scalar (a : K) : R := .scale a .unit

def remainder (f : R) (a : K) (i : TreeN) :=
    Q p (E p f ((X) i)) (S p a ((X) i)) + Q p (E p f ((Y) i)) (S p a ((Y) i))

def bias (f : R) (q : C) (i : TreeN) :=
    T * (q.2 * B p (skew p f ((X) i)) ((Y) i))

theorem exact_cost (f : R) (q : C) (i : TreeN) :
    cost p c f q i + bias p c f q i = remainder p c f q.1 i + T * (q.2*q.2) := by
    unfold cost bias remainder skew
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm p (E p (r181ResponseStar f) _),
        ← r181ResponseStar_pair,left_distrib,mul_neg,left_distrib T,
        add_add_add_comm,left_error,right_error,add_add_add_comm,omegaRealTwo,right_distrib,one_mul]

theorem prefix_cost (f : R) (q : C) :
    ∃ M : K, ∀ n : TreeN,
      T * (q.2*q.2) * natR n + Sum (L n) (remainder p c f q.1) ≤ Sum (L n) (cost p c f q) + M := by
    obtain ⟨m,hm⟩ := band p c q.2 (skew p f) (cl104_cut_skew_small p f)
    refine ⟨m,fun n => ?_⟩
    have hh := SComplex.sumRL_congr (L n) (fun i _ => exact_cost p c f q i)
    rw [SComplex.sumRL_add,SComplex.sumRL_add] at hh
    have hc : Sum (L n) (fun _ => T * (q.2*q.2)) = T * (q.2*q.2) * natR n := by
        rw [← NormBarrier.ones,← SComplex.sumRL_mul_left]
        exact SComplex.sumRL_congr _ (fun _ _ => (mul_one _).symm)
    rw [add_comm,← hc,← hh]
    exact TreeR.add_le_add_left _ (hm n)

theorem mean_bound (f : R) (q : C) (a : K)
    (h : ∀ n, Sum (L n) (cost p c f q) ≤ a * natR n) : T * (q.2*q.2) ≤ a := by
    obtain ⟨m,hm⟩ := prefix_cost p c f q
    apply TreeR.le_of_not_lt
    intro he
    have hd := TreeR.add_lt_add_right (-a) he
    rw [add_neg_cancel] at hd
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hd : RApart (T * (q.2*q.2) + -a) 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (u*m)
    have hb := TreeR.mul_lt_mul_of_pos_left hd hn
    rw [← mul_assoc,hu,one_mul,right_distrib,neg_mul] at hb
    have hr : 𝟘 ≤ Sum (L n) (remainder p c f q.1) := by
        apply SComplex.sumRL_nonneg
        intro i _
        have hh := TreeR.add_le_add (NormBarrier.metric_nonneg p (E p f ((X) i)) (S p q.1 ((X) i)))
          (NormBarrier.metric_nonneg p (E p f ((Y) i)) (S p q.1 ((Y) i)))
        rw [zero_add] at hh
        exact hh
    have hs := TreeR.add_le_add_left (T * (q.2*q.2) * natR n) hr
    rw [add_zero] at hs
    have hk := TreeR.add_le_add_right (-(a*natR n))
      (TreeR.le_trans hs (TreeR.le_trans (hm n) (TreeR.add_le_add_right m (h n))))
    rw [add_right_comm (a*natR n),add_neg_cancel,zero_add] at hk
    exact TreeR.not_lt_of_le hk hb

theorem barrier (f : R) (q : C) (ε : K) (h : ∀ i, cost p c f q i ≤ ε + ε) :
    q.2*q.2 ≤ ε := by
    have hb : T * (q.2*q.2) ≤ ε + ε := by
        apply mean_bound p c f q
        intro n
        rw [← NormBarrier.ones,← SComplex.sumRL_mul_left]
        exact SComplex.sumRL_le _ (fun i _ => by rw [mul_one]; exact h i)
    rw [omegaRealTwo,right_distrib,one_mul] at hb
    apply TreeR.le_of_not_lt
    intro hl
    have he := TreeR.add_lt_add_right ε hl
    rw [add_comm (q.2*q.2) ε] at he
    exact TreeR.not_lt_of_le hb (TreeR.lt_trans he (TreeR.add_lt_add_right (q.2*q.2) hl))

theorem right_unit (i : TreeN) : B p ((Y) i) ((Y) i) = 𝟙 := by
    rw [gram,zero_mul,one_mul,zero_add]

theorem scalar_error (x z : V p) (a b : K) :
    Q p (S p a x) (A p (S p a x) (S p b z)) = b*b * B p z z := by
    have hh : D p (S p a x) (A p (S p a x) (S p b z)) =
        omegaHaarCompletion_neg p (S p b z) := by
        apply omegaHaarCompletion_pair_ext
        intro u
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            neg_add,← add_assoc,add_neg_cancel,zero_add,omegaHaarCompletion_pair_neg_right]
    rw [r73HaarSqDist,hh,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,neg_neg,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,mul_assoc]

def test (f : R) (q : C) (ε : K) :=
    ∀ i, Q p (E p f ((X) i)) (W i q) ≤ ε ∧ Q p (E p f ((Y) i)) (W i (-q.2,q.1)) ≤ ε

theorem sharp (q : C) (ε : K) : (∃ f, test p c f q ε) ↔ q.2*q.2 ≤ ε := by
    constructor
    · rintro ⟨f,h⟩
      exact barrier p c f q ε (fun i => TreeR.add_le_add (h i).1 (h i).2)
    · intro he
      refine ⟨scalar q.1,fun i => ?_⟩
      have hh := combine p c i (-q.2,q.1)
      rw [omegaHaarCompletion_add_comm] at hh
      constructor
      · change Q p (S p q.1 ((X) i)) (W i q) ≤ ε
        rw [combine p c i q,scalar_error,right_unit,mul_one]
        exact he
      · change Q p (S p q.1 ((Y) i)) (W i (-q.2,q.1)) ≤ ε
        rw [hh,scalar_error,NormBarrier.pulse_unit,mul_one,neg_mul_neg]
        exact he

open CNNA.OrbitShift

variable (b : TreeN) (t : K) (weak : Bool)

local notation "r" => (cl104A b * cl104A b)
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "U" => translate p c b t weak
local notation "P" => r173RotationMul
local notation "H" => PortHolonomy.Acts p c b t weak

theorem split_mode (ht : (𝟙+r)*t=𝟙) (q : C) (i j : TreeN) (w : C) :
    U i j (P q w) = A p (S p q.1 (U i j w)) (S p q.2 (U i j (P J w))) := by
    induction j using TreeN.induction with
    | h0 =>
        change W i (P q w) = A p (S p q.1 (W i w)) (S p q.2 (W i (P J w)))
        apply omegaHaarCompletion_pair_ext
        intro z
        rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_comm p z,
            omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,read_pair,read_pair,read_pair,r179Complex_i_mul]
        dsimp only [r173RotationMul]
        rw [right_distrib,right_distrib,neg_mul,add_comm (q.2*w.1*_),add_add_add_comm,
            left_distrib q.1,left_distrib q.2,neg_mul,mul_neg,← mul_assoc,← mul_assoc,← mul_assoc,
            ← mul_assoc]
    | hs j ih =>
        change G (U i j (P q w)) =
            A p (S p q.1 (G (U i j w))) (S p q.2 (G (U i j (P J w))))
        rw [ih,backwards_add p c b t weak ht,backwards_scale p c b t weak ht,
            backwards_scale p c b t weak ht]

theorem decompose (ht : (𝟙+r)*t=𝟙) (q : C) {x y : V p} (h : H q x y) :
    ∃ z, H J x z ∧ y = A p (S p q.1 x) (S p q.2 z) := by
    induction h with
    | zero =>
        exact ⟨_,.zero,by rw [omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]⟩
    | mode i j w => exact ⟨_,.mode i j w,split_mode p c b t weak ht q i j w⟩
    | add _ _ h₁ h₂ =>
        obtain ⟨z,hz,rfl⟩ := h₁
        obtain ⟨u,hu,rfl⟩ := h₂
        refine ⟨_,.add hz hu,?_⟩
        apply omegaHaarCompletion_pair_ext
        intro w
        simp only [omegaHaarCompletion_scale_add,omegaHaarCompletion_pair_add_right]
        rw [add_add_add_comm]
    | scale a _ ih =>
        obtain ⟨z,hz,rfl⟩ := ih
        refine ⟨_,.scale a hz,?_⟩
        rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,
            omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
            omegaHaarCompletion_scale_mul,mul_comm a q.1,mul_comm a q.2]

theorem optimal (ht : (𝟙+r)*t=𝟙) (q : C) {x y : V p} (h : H q x y) :
    Q p (E p (scalar q.1) x) y = q.2*q.2 * B p x x := by
    obtain ⟨z,hz,rfl⟩ := decompose p c b t weak ht q h
    have hj : r173RotationUnit J := by
        change (𝟘 : K)*𝟘 + 𝟙*𝟙 = 𝟙
        rw [zero_mul,one_mul,zero_add]
    change Q p (S p q.1 x) _ = _
    rw [scalar_error,PortHolonomy.sum_pair p c b t weak ht J hj hz hz]

def uniform (f : R) (q : C) (ε : K) :=
    ∀ x y, H q x y → B p x x = 𝟙 → Q p (E p f x) y ≤ ε

theorem acts_sharp (ht : (𝟙+r)*t=𝟙) (q : C) (ε : K) :
    (∃ f, uniform p c b t weak f q ε) ↔ q.2*q.2 ≤ ε := by
    constructor
    · rintro ⟨f,h⟩
      apply (sharp p c q ε).mp
      refine ⟨f,fun i => ?_⟩
      have ha : H q (U i o I) (U i o (P q I)) := .mode _ _ _
      have hb : H q (U i o J) (U i o (P q J)) := .mode _ _ _
      rw [r173Rotation_mul_one] at ha
      rw [r173Rotation_mul_comm,r179Complex_i_mul] at hb
      exact ⟨h _ _ ha (NormBarrier.pulse_unit p c i),h _ _ hb (right_unit p c i)⟩
    · intro he
      refine ⟨scalar q.1,fun x y h hu => ?_⟩
      rw [optimal p c b t weak ht q h,hu,mul_one]
      exact he

theorem exact_iff (ht : (𝟙+r)*t=𝟙) (q : C) :
    (∃ f : R, ∀ x y, H q x y → E p f x = y) ↔ q.2=𝟘 := by
    constructor
    · rintro ⟨f,h⟩
      apply (omegaReal_square_eq_zero_iff _).mp
      apply TreeR.le_antisymm _ (omegaReal_square_nonneg _)
      apply (acts_sharp p c b t weak ht q 𝟘).mp
      refine ⟨f,fun x y hxy _ => ?_⟩
      rw [h x y hxy,NormBarrier.metric,add_neg_cancel,neg_add_cancel,zero_add]
      exact TreeR.le_refl _
    · intro he
      refine ⟨scalar q.1,fun x y hxy => ?_⟩
      have hh := optimal p c b t weak ht q hxy
      rw [he,zero_mul,zero_mul,r73HaarSqDist,← omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_definite,omegaHaarCompletion_difference_zero_iff] at hh
      exact hh

theorem uniform_iff (ht : (𝟙+r)*t=𝟙) (q : C) :
    (∀ ε : K, 𝟘 < ε → ∃ f : R, uniform p c b t weak f q ε) ↔ q.2=𝟘 := by
    constructor
    · intro h
      apply (omegaReal_square_eq_zero_iff _).mp
      apply TreeR.le_antisymm _ (omegaReal_square_nonneg _)
      apply TreeR.le_of_not_lt
      intro hp
      have hh := TreeR.lt_cotrans (ofQ omegaHalfQ * (q.2*q.2)) hp
      have h₁ := LoopCharacters.half_double (q.2*q.2)
      rw [left_distrib] at h₁
      rcases hh with hpos|hlt
      · have hb := (acts_sharp p c b t weak ht q _).mp (h _ hpos)
        have h₂ := TreeR.add_lt_add_right (ofQ omegaHalfQ * (q.2*q.2)) hpos
        rw [zero_add,h₁] at h₂
        exact TreeR.not_lt_of_le hb h₂
      · have hpos : 𝟘 < ofQ omegaHalfQ * (q.2*q.2) := by
            have he := TreeR.add_lt_add_right (-(ofQ omegaHalfQ * (q.2*q.2))) hlt
            have h₃ := congrArg (fun x : K => x + -(ofQ omegaHalfQ * (q.2*q.2))) h₁
            rw [add_assoc,add_neg_cancel,add_zero] at h₃
            rw [add_neg_cancel,← h₃] at he
            exact he
        exact TreeR.not_lt_of_le ((acts_sharp p c b t weak ht q _).mp (h _ hpos)) hlt
    · intro he ε hε
      apply (acts_sharp p c b t weak ht q _).mpr
      rw [he,zero_mul]
      exact TreeR.le_of_lt hε

end CNNA.SkewBarrier
