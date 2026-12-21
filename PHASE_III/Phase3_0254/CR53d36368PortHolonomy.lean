import Phase3_0254.CR53d36368OrbitShift
import Phase3_0253.CR5901637bMemoryWitness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.LoopCharacters

namespace CNNA.PortHolonomy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "a" => cl104A b
local notation "r" => (a*a)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "T" => translate p c b t weak

inductive Acts (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool) (q : C) :
    V p → V p → Prop where
    | zero : Acts p c b t weak q (Z p) (Z p)
    | mode (i j : TreeN) (w : C) : Acts p c b t weak q
        (translate p c b t weak i j w) (translate p c b t weak i j (P q w))
    | add {x y u v : V p} : Acts p c b t weak q x y → Acts p c b t weak q u v →
        Acts p c b t weak q (A p x u) (A p y v)
    | scale (k : K) {x y : V p} : Acts p c b t weak q x y →
        Acts p c b t weak q (S p k x) (S p k y)

local notation "R" => Acts p c b t weak

theorem unit_dot (q : C) (hq : r173RotationUnit q) (u v : C) :
    (P q u).1*(P q v).1+(P q u).2*(P q v).2 = u.1*v.1+u.2*v.2 := by
    dsimp only [r173RotationMul]
    rw [r173Rotation_dot_identity]
    change r173RotationNorm q * _ = _
    rw [hq,one_mul]

theorem mode_pair (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (i j k l : TreeN) (u v : C) :
    B p (T i j (P q u)) (T k l (P q v)) = B p (T i j u) (T k l v) := by
    rw [wandering p c b t weak ht,wandering p c b t weak ht,unit_dot q hq]

theorem mode_sum (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (i j : TreeN) (w : C) {x y : V p} (h : R q x y) :
    B p (T i j (P q w)) y = B p (T i j w) x := by
    induction h with
    | zero => rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
    | mode k l v => exact mode_pair p c b t weak ht q hq i j k l w v
    | add _ _ h₁ h₂ =>
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h₁,h₂]
    | scale _ _ ih =>
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,ih]

theorem sum_pair (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y u v : V p} (h : R q x y) (g : R q u v) : B p y v = B p x u := by
    induction h with
    | zero => rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
    | mode i j w => exact mode_sum p c b t weak ht q hq i j w g
    | add _ _ h₁ h₂ =>
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h₁,h₂]
    | scale _ _ ih =>
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,ih]

theorem single_valued (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y z : V p} (h : R q x y) (g : R q x z) : y = z := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    have hu {u v : V p} (hh : R q x u) (gg : R q x v) := sum_pair p c b t weak ht q hq hh gg
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,hu h h,hu h g,hu g h,hu g g,
        add_neg_cancel]

theorem forward (ht : (𝟙+r)*t=𝟙) (q : C) {x y : V p} (h : R q x y) :
    R q (F x) (F y) := by
    induction h with
    | zero => rw [MemoryLaw.linear_zero]; exact .zero
    | mode i j w =>
        rw [translation p c b t weak ht,translation p c b t weak ht]
        exact .mode _ _ _
    | add _ _ h₁ h₂ =>
        rw [MemoryLaw.linear_add,MemoryLaw.linear_add]
        exact .add h₁ h₂
    | scale k _ ih =>
        rw [MemoryLaw.linear_scale,MemoryLaw.linear_scale]
        exact .scale k ih

theorem backward (ht : (𝟙+r)*t=𝟙) (q : C) {x y : V p} (h : R q x y) :
    R q (G x) (G y) := by
    induction h with
    | zero =>
        have hz := (MemoryLaw.reversible p c b t ht weak (Z p)).1
        rw [MemoryLaw.linear_zero] at hz
        rw [hz]
        exact .zero
    | mode i j w => exact .mode i (s j) w
    | add _ _ h₁ h₂ =>
        rw [backwards_add p c b t weak ht,backwards_add p c b t weak ht]
        exact .add h₁ h₂
    | scale k _ ih =>
        rw [backwards_scale p c b t weak ht,backwards_scale p c b t weak ht]
        exact .scale k ih

theorem invert (q : C) (hq : r173RotationUnit q) {x y : V p} (h : R q x y) :
    R (bar q) y x := by
    induction h with
    | zero => exact .zero
    | mode i j w =>
        have hm : R (bar q) (T i j (P q w)) (T i j (P (bar q) (P q w))) := .mode _ _ _
        rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (bar q),r173Rotation_mul_inv q hq,
            r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one] at hm
        exact hm
    | add _ _ h₁ h₂ => exact .add h₁ h₂
    | scale k _ ih => exact .scale k ih

def Span (x : V p) : Prop := R r173RotationOne x x

theorem endpoints (q : C) {x y : V p} (h : R q x y) :
    Span p c b t weak x ∧ Span p c b t weak y := by
    have hm (i j : TreeN) (w : C) : R r173RotationOne (T i j w) (T i j w) := by
        have hn : R r173RotationOne (T i j w) (T i j (P r173RotationOne w)) := .mode _ _ _
        rw [r173Rotation_mul_comm,r173Rotation_mul_one] at hn
        exact hn
    unfold Span
    induction h with
    | zero => exact ⟨.zero,.zero⟩
    | mode i j w => exact ⟨hm i j w,hm i j _⟩
    | add _ _ h₁ h₂ => exact ⟨.add h₁.1 h₂.1,.add h₁.2 h₂.2⟩
    | scale k _ ih => exact ⟨.scale k ih.1,.scale k ih.2⟩

theorem change_rotation (q d : C) {x y : V p} (h : R q x y) :
    ∃ z, R d y z ∧ R (P d q) x z := by
    induction h with
    | zero => exact ⟨Z p,.zero,.zero⟩
    | mode i j w =>
        refine ⟨T i j (P d (P q w)),.mode _ _ _,?_⟩
        rw [← r173Rotation_mul_assoc]
        exact .mode _ _ _
    | add _ _ h₁ h₂ =>
        obtain ⟨u,hu,hu'⟩ := h₁
        obtain ⟨v,hv,hv'⟩ := h₂
        exact ⟨A p u v,.add hu hv,.add hu' hv'⟩
    | scale k _ ih =>
        obtain ⟨u,hu,hu'⟩ := ih
        exact ⟨S p k u,.scale k hu,.scale k hu'⟩

theorem total (q : C) {x : V p} (h : Span p c b t weak x) :
    ∃ y, R q x y := by
    obtain ⟨y,hy,_⟩ := change_rotation p c b t weak r173RotationOne q h
    exact ⟨y,hy⟩

theorem product (ht : (𝟙+r)*t=𝟙) (q d : C) (hd : r173RotationUnit d)
    {x y z : V p} (h : R q x y) (g : R d y z) : R (P d q) x z := by
    obtain ⟨w,hw,gw⟩ := change_rotation p c b t weak q d h
    rw [single_valued p c b t weak ht d hd g hw]
    exact gw

def orient (flipped : Bool) (x : C) : C := if flipped then bar x else x

def chart (L J : V p) (flipped : Bool) (w : C) : V p :=
    r169Frame p L J (orient flipped w).1 (orient flipped w).2

theorem orient_product (flipped : Bool) (q w : C) :
    orient flipped (P q w) = P (orient flipped q) (orient flipped w) := by
    cases flipped
    · rfl
    · exact conjugate_product q w

theorem twice_orient (flipped : Bool) (q : C) : orient flipped (orient flipped q) = q := by
    cases flipped
    · rfl
    · change bar (bar q) = q
      simp only [r173RotationInv,neg_neg]

theorem orient_unit (flipped : Bool) (q : C) (hq : r173RotationUnit q) :
    r173RotationUnit (orient flipped q) := by
    cases flipped
    · exact hq
    · change r173RotationUnit (bar q)
      simp only [r173RotationUnit,r173RotationInv,r173RotationNorm,neg_mul,mul_neg,neg_neg]
      exact hq

theorem chart_gram (ht : (𝟙+r)*t=𝟙) (L J : V p) (h : r170OrthonormalFrame p L J)
    (flipped : Bool) (i j : TreeN) (u v : C) :
    B p (chart p L J flipped u) (chart p L J flipped v) = B p (T i j u) (T i j v) := by
    rw [wandering p c b t weak ht,ite_eq_left rfl,chart,chart,
        r169Frame_pair p L J 𝟙 𝟙 h.1 h.2.1 h.2.2,one_mul,one_mul]
    cases flipped
    · rfl
    · change (bar u).1*(bar v).1 + (bar u).2*(bar v).2 = _
      simp only [r173RotationInv,neg_mul,mul_neg,neg_neg]

theorem chart_action (L J : V p) (H : R165Endo p) (q : C) (h : Implements p L J H q)
    (flipped : Bool) (w : C) :
    H (chart p L J flipped w) = chart p L J flipped (P (orient flipped q) w) := by
    unfold chart
    rw [orient_product,twice_orient]
    exact congrArg Prod.fst (h (orient flipped w,w))

def Transfer (L J : V p) (H : R165Endo p) (flipped : Bool) (q : C) : Prop :=
    r173RotationUnit q ∧
    (∀ w, H (chart p L J flipped w) = chart p L J flipped (P q w)) ∧
    (∀ i j w, R q (T i j w) (T i j (P q w))) ∧
    (∀ x, Span p c b t weak x → ∃ y, R q x y ∧ ∀ z, R q x z → y = z) ∧
    (∀ x y u v, R q x y → R q u v → B p y v = B p x u) ∧
    (∀ x y, R q x y → R q (F x) (F y) ∧ R q (G x) (G y) ∧ R (bar q) y x)

theorem transfer (ht : (𝟙+r)*t=𝟙) (L J : V p) (H : R165Endo p) (q : C)
    (hq : r173RotationUnit q) (h : Implements p L J H q) (flipped : Bool) :
    Transfer p c b t weak L J H flipped (orient flipped q) := by
    have hu := orient_unit flipped q hq
    refine ⟨hu,chart_action p L J H q h flipped,fun _ _ _ => .mode _ _ _,?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ := total p c b t weak (orient flipped q) hx
      exact ⟨y,hy,fun _ hz => single_valued p c b t weak ht _ hu hy hz⟩
    · intro x y u v hh gg
      exact sum_pair p c b t weak ht _ hu hh gg
    · intro x y hh
      exact ⟨forward p c b t weak ht _ hh,backward p c b t weak ht _ hh,invert p c b t weak _ hu hh⟩

theorem all_loops (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (M : r173Marking k) :
    ∃ L J : V p, r170OrthonormalFrame p L J ∧
        (∀ U, r171FrameMember p L J U ↔ r173MarkingMember p v k M U) ∧
        ∀ H : R165Endo p, r173Holonomy p v k M H →
        ∃ q : C, Implements p L J H q ∧
            ∀ flipped, Transfer p c b t weak L J H flipped (orient flipped q) := by
    obtain ⟨L,J,hf,hm,hall⟩ := loop_frame p v k M
    refine ⟨L,J,hf,hm,?_⟩
    intro H hH
    obtain ⟨q,hq,hi⟩ := hall H hH
    exact ⟨q,hi,transfer p c b t weak ht L J H q hq hi⟩

theorem translated_injective (ht : (𝟙+r)*t=𝟙) (i j : TreeN) {u v : C}
    (h : T i j u = T i j v) : u = v := by
    have hh := congrArg (UnaryPath.iterate F (o+j)) h
    rw [move p c b t weak ht,move p c b t weak ht] at hh
    have he := congrArg (fun x => PairedRadiation.atOut p c x (o+i)) hh
    rw [PairedRadiation.read_write,PairedRadiation.read_write] at he
    exact he

theorem distinct_charts (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (M : r173Marking k) :
    ¬ ¬ ∃ (L J : V p) (H : R165Endo p) (q : C),
        r170OrthonormalFrame p L J ∧
        (∀ U, r171FrameMember p L J U ↔ r173MarkingMember p v k M U) ∧
        r173Holonomy p v k M H ∧ Implements p L J H q ∧
        Transfer p c b t weak L J H false q ∧
        Transfer p c b t weak L J H true (bar q) ∧ q.2 ≠ 𝟘 ∧
        ∀ i j, R q (T i j r173RotationOne) (T i j q) ∧
            R (bar q) (T i j r173RotationOne) (T i j (bar q)) ∧
            T i j q ≠ T i j (bar q) := by
    obtain ⟨L,J,H,D,q,d,hf,hm,hH,hD,hq,hd,hi,hj,_,_,_,hne⟩ :=
        distinguished_characters p v k M
    intro hno
    have hh : ¬ ¬ ∃ (E : R165Endo p) (w : C), r173Holonomy p v k M E ∧
        r173RotationUnit w ∧ Implements p L J E w ∧ w ≠ bar w := by
        intro hnone
        exact hnone ⟨H,q,hH,hq,hi,fun he => hnone ⟨D,d,hD,hd,hj,fun e => hne (Prod.ext he e)⟩⟩
    apply hh
    rintro ⟨E,w,hE,hw,hI,hne'⟩
    apply hno
    have hu := transfer p c b t weak ht L J E w hw hI
    refine ⟨L,J,E,w,hf,hm,hE,hI,hu false,hu true,(nonreal_iff w).mp hne',?_⟩
    intro i j
    have hg (z : C) : R z (T i j r173RotationOne) (T i j z) := by
        have h : R z (T i j r173RotationOne) (T i j (P z r173RotationOne)) := .mode _ _ _
        rw [r173Rotation_mul_one] at h
        exact h
    exact ⟨hg w,hg _,fun e => hne' (translated_injective p c b t weak ht i j e)⟩

local notation "M" => MemoryGeometry.ray p c b t
local notation "W" => PairedRadiation.write p c o

theorem finite_inside (ht : (𝟙+r)*t=𝟙) {x : V p} (h : Span p c b t weak x) :
    memorySpan p c b t weak x := by
    intro D hD hM
    have hh (q : C) {u v : V p} (hu : R q u v) : D u := by
        induction hu with
        | zero => exact hD.zero
        | mode i j w => exact hD.translates (hD.fresh ht (fun d => hM _ ⟨d,rfl⟩)) i j w
        | add _ _ h₁ h₂ => exact hD.add h₁ h₂
        | scale k _ ih => exact hD.scale k ih
    exact hh _ h

def RayLaw (q : C) (f : Bool → V p) : Prop :=
    ∀ d, F (f d) = A p (S p r (f (FeedbackLaw.follow weak d))) (W (P q (WeightedPair.shape b d)))

theorem ray_necessity (ht : (𝟙+r)*t=𝟙) (q : C) (U : V p → V p)
    (hu : ∀ x y, U (A p x y) = A p (U x) (U y))
    (hs : ∀ u x, U (S p u x) = S p u (U x))
    (hf : ∀ x, U (F x) = F (U x)) (hw : ∀ w, U (W w) = W (P q w)) :
    RayLaw p c b t weak q (fun d => U (M d)) := by
    intro d
    rw [← hf,MemoryLaw.on_ray p c b t ht,hu,hs,hw]

theorem ray_determines_rotation (ht : (𝟙+r)*t=𝟙) (q z : C) (hq : r173RotationUnit q)
    (hz : r173RotationUnit z) (f : Bool → V p)
    (h : RayLaw p c b t weak q f) (g : RayLaw p c b t weak z f) : q = z := by
    have he (d : Bool) : W (P q (WeightedPair.shape b d)) = W (P z (WeightedPair.shape b d)) := by
        have h₀ := (h d).symm.trans (g d)
        apply omegaHaarCompletion_pair_ext p
        intro u
        have h₁ := congrArg (B p u) h₀
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at h₁
        have h₂ := congrArg (fun y => -(B p u (S p r (f (FeedbackLaw.follow weak d)))) + y) h₁
        rw [← add_assoc,← add_assoc,neg_add_cancel,zero_add,zero_add] at h₂
        exact h₂
    obtain ⟨u,v,huv⟩ := basis p c b r173RotationOne
    let x := A p (S p u (W (P q (WeightedPair.shape b false)))) (S p v (W (P q (WeightedPair.shape b true))))
    have ha (l : C) (hl : r173RotationUnit l)
        (heq : ∀ d, W (P q (WeightedPair.shape b d)) = W (P l (WeightedPair.shape b d))) : T o o l = x := by
        have hw : R l (T o o r173RotationOne) (T o o (P l r173RotationOne)) := .mode _ _ _
        rw [r173Rotation_mul_one] at hw
        apply single_valued p c b t weak ht l hl hw
        change R l (W r173RotationOne) x
        unfold x
        rw [← huv,heq,heq]
        have hw₁ (w : C) : R l (T o o w) (T o o (P l w)) := .mode _ _ _
        exact .add (.scale u (hw₁ (WeightedPair.shape b false))) (.scale v (hw₁ (WeightedPair.shape b true)))
    exact translated_injective p c b t weak ht o o ((ha q hq (fun _ => rfl)).trans (ha z hz he).symm)

theorem ray_unique (ht : (𝟙+r)*t=𝟙) (q : C) (f g : Bool → V p)
    (h : RayLaw p c b t weak q f) (j : RayLaw p c b t weak q g) (d : Bool) : f d = g d := by
    let D := omegaHaarCompletion_difference p
    let e := fun i => B p (D (f i) (g i)) (D (f i) (g i))
    have step (i : Bool) : e i = (r*r)*e (FeedbackLaw.follow weak i) := by
        have h₁ : D (F (f i)) (F (g i)) =
            S p r (D (f (FeedbackLaw.follow weak i)) (g (FeedbackLaw.follow weak i))) := by
            rw [h i,j i]
            apply omegaHaarCompletion_pair_ext p
            intro u
            dsimp only [D]
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_add_right,neg_add,add_add_add_comm,add_neg_cancel,add_zero,
                omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
                left_distrib,mul_neg]
        have h₂ : e i = B p (D (F (f i)) (F (g i))) (D (F (f i)) (F (g i))) := by
            simp only [e,D,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
                MemoryLaw.pair p c b t ht]
        rw [h₂,h₁,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc]
    have sq (x : K) (hx : 𝟘 < x ∧ x < 𝟙) : 𝟘 < x*x ∧ x*x < 𝟙 := by
        have h₀ := TreeR.mul_lt_mul_of_pos_left hx.1 hx.2
        rw [mul_one] at h₀
        exact ⟨TreeR.mul_pos hx.1 hx.1,TreeR.lt_trans h₀ hx.2⟩
    have hu := (sq (r*r) (sq r (PaperFNativeSampling.native_outlet_survival_interval b))).2
    have hp := TreeR.add_lt_add_right (-((r*r)*(r*r))) hu
    rw [add_neg_cancel] at hp
    obtain ⟨u,hu'⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    have hh := step d
    rw [step (FeedbackLaw.follow weak d),FeedbackLaw.flip_twice,← mul_assoc] at hh
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    change e d = 𝟘
    have he : (𝟙 + -((r*r)*(r*r))) * e d = 𝟘 := by
        rw [right_distrib,one_mul,neg_mul,← hh,add_neg_cancel]
    rw [← one_mul (e d),← hu',mul_comm _ u,mul_assoc,he,mul_zero]

end CNNA.PortHolonomy
