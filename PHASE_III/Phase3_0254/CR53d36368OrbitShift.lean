import Phase3_0253.CR5901637bMemoryIdentification

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.FeedbackLaw
open CNNA.MemoryGeometry CNNA.WeightedPair CNNA.MemoryLaw

namespace CNNA.OrbitShift

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => r73HaarSqDist
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r
local notation "M" => ray p c b t
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "W" => write p c

theorem shift (f : V p → V p) (n : TreeN) (x : V p) : I f (s n) x = I f n (f x) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact congrArg f ih

theorem cancel (f g : V p → V p) (h : ∀ x, f (g x) = x) (n : TreeN) (x : V p) :
    I f n (I g n x) = x := by
    induction n with
    | nil => rfl
    | cons e n ih =>
        cases e
        change I f (s n) (g (I g n x)) = x
        rw [shift p f,h,ih]

theorem backward_pair (ht : (𝟙+r)*t=𝟙) (x y : V p) :
    B p (G x) (G y) = B p x y := by
    rw [← MemoryLaw.pair p c b t ht weak (G x) (G y),
        (reversible p c b t ht weak x).2,(reversible p c b t ht weak y).2]

theorem forward_write (n : TreeN) (w : K × K) : I F n (W o w) = W n w := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change F (I F n (W o w)) = W (s n) w
        rw [ih,fly]

theorem backward_write (ht : (𝟙+r)*t=𝟙) (n : TreeN) (w : K × K) :
    I G n (W n w) = W o w := by
    rw [← forward_write p c b t weak n w]
    exact cancel p G F (fun x => (reversible p c b t ht weak x).1) n _

def translate (i j : TreeN) (w : K × K) := I G j (W i w)

theorem translation (ht : (𝟙+r)*t=𝟙) (i j : TreeN) (w : K × K) :
    F (translate p c b t weak i j w) = translate p c b t weak (s i) j w := by
    induction j with
    | nil => exact fly p c b t weak i w
    | cons e j ih =>
        cases e
        change F (G (I G j (W i w))) = G (I G j (W (s i) w))
        rw [(reversible p c b t ht weak _).2]
        exact ((reversible p c b t ht weak _).1).symm.trans (congrArg G ih)

theorem translated (ht : (𝟙+r)*t=𝟙) (i j n : TreeN) (w : K × K) :
    I F n (translate p c b t weak i j w) = translate p c b t weak (n+i) j w := by
    induction n with
    | nil =>
        change translate p c b t weak i j w = translate p c b t weak (o+i) j w
        rw [TreeN.zero_add]
    | cons e n ih =>
        cases e
        change F (I F n _) = translate p c b t weak (s n+i) j w
        rw [ih,translation p c b t weak ht,TreeN.succ_add]

theorem move (ht : (𝟙+r)*t=𝟙) (i j n : TreeN) (w : K × K) :
    I F (n+j) (translate p c b t weak i j w) = W (n+i) w := by
    rw [translated p c b t weak ht,TreeN.add_comm n j,TreeN.add_assoc]
    unfold translate
    have hu : W (j+(n+i)) w = I F j (W (n+i) w) := by
        have hh := translated p c b t weak ht (n+i) o j w
        exact hh.symm
    rw [hu]
    exact cancel p G F (fun x => (reversible p c b t ht weak x).1) j _

theorem same_index (ht : (𝟙+r)*t=𝟙) (i j k l : TreeN) (u : K × K)
    (h : l+i = j+k) : translate p c b t weak i j u = translate p c b t weak k l u := by
    have he := move p c b t weak ht i j l u
    rw [h,← move p c b t weak ht k l j u,TreeN.add_comm l j] at he
    have hg := congrArg (I G (j+l)) he
    rw [cancel p G F (fun x => (reversible p c b t ht weak x).1),
        cancel p G F (fun x => (reversible p c b t ht weak x).1)] at hg
    exact hg

theorem wandering (ht : (𝟙+r)*t=𝟙) (i j k l : TreeN) (u v : K × K) :
    B p (translate p c b t weak i j u) (translate p c b t weak k l v) =
        if l+i = j+k then u.1*v.1+u.2*v.2 else 𝟘 := by
    rw [← cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak) (l+j),
        move p c b t weak ht,TreeN.add_comm l j,move p c b t weak ht]
    by_cases h : l+i = j+k
    · rw [ite_eq_left h,h,gram]
    · rw [ite_eq_right h,cross_time p c h]

theorem forward_ray (first : Bool) (n : TreeN) :
    I F n (M first) = evolve p c b t weak first n := by
    induction n with
    | nil => rfl
    | cons e n ih =>
        cases e
        exact congrArg F ih

def partialTrain (first : Bool) (n : TreeN) := I G n (train p c b (orders weak first) n o)

theorem tail_energy (ht : (𝟙+r)*t=𝟙) (first : Bool) (n : TreeN) :
    Q p (M first) (partialTrain p c b t weak first n) = D n * D n := by
    rw [← StrongProduct.distance p (I F n) (cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak) n),
        forward_ray,partialTrain,cancel p F G (fun x => (reversible p c b t ht weak x).2),
        unrolled p c b t ht]
    have hh (x y : V p) : omegaHaarCompletion_difference p (A p x y) y = x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_assoc,add_neg_cancel,add_zero]
    rw [r73HaarSqDist,hh,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,ray_unit p c b t ht,mul_one]

theorem reconstruction (ht : (𝟙+r)*t=𝟙) (first : Bool) :
    OmegaHaarCompletionConverges p (partialTrain p c b t weak first) (M first) := by
    apply (r73_haarConverges_iff_sqDist p _ _).2
    have h := PaperFOutletLimit.fixed_tail_limit b
    have h₂ := TreeR.converges_mul h h
    rw [mul_zero] at h₂
    intro k
    obtain ⟨m,hm⟩ := h₂ k
    refine ⟨m,fun n hn => ?_⟩
    rw [tail_energy p c b t weak ht]
    have hp := (hm n hn).1
    rw [zero_add] at hp
    exact hp

theorem backwards_add (ht : (𝟙+r)*t=𝟙) (x y : V p) : G (A p x y) = A p (G x) (G y) := by
    conv => rhs; rw [← (reversible p c b t ht weak (A p (G x) (G y))).1,linear_add,
        (reversible p c b t ht weak x).2,(reversible p c b t ht weak y).2]

theorem backwards_scale (ht : (𝟙+r)*t=𝟙) (u : K) (x : V p) : G (S p u x) = S p u (G x) := by
    conv => rhs; rw [← (reversible p c b t ht weak (S p u (G x))).1,linear_scale,
        (reversible p c b t ht weak x).2]

def pastSum (first : Bool) : TreeN → V p
    | [] => Z p
    | _ :: m => A p (S p (D m) (translate p c b t weak o (s m) (shape b (orders weak first m))))
        (pastSum first m)

theorem partial_step (ht : (𝟙+r)*t=𝟙) (first : Bool) (n : TreeN) :
    partialTrain p c b t weak first (s n) =
    A p (S p (D n) (translate p c b t weak o (s n) (shape b (orders weak first n))))
        (partialTrain p c b t weak first n) := by
    let d := orders weak first
    have hu : train p c b d (s n) o =
        A p (S p (D n) (W o (shape b (d n)))) (F (train p c b d n o)) := by
        rw [travel p c b F (linear_add p c b t weak) (linear_scale p c b t weak)
            (fly p c b t weak)]
        rfl
    have hh : I G (s n) (F (train p c b d n o)) = I G n (train p c b d n o) := by
        rw [shift p G,(reversible p c b t ht weak _).1]
    change I G (s n) (train p c b d (s n) o) = _
    rw [hu,cl104_iterate_add p G (backwards_add p c b t weak ht),
        cl104_iterate_scale p G (backwards_scale p c b t weak ht),hh]
    rfl

theorem finite_sum (ht : (𝟙+r)*t=𝟙) (first : Bool) (n : TreeN) :
    partialTrain p c b t weak first n = pastSum p c b t weak first n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change partialTrain p c b t weak first (s n) = _
        rw [partial_step p c b t weak ht,ih]
        rfl

theorem pulse_det :
    q*q + -((a*q)*(a*q)) = (q*q)*(q*q) := by
    have he : 𝟙 + -r = q*q := by
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    rw [EmissionBalance.square_factor,← he,right_distrib]
    rw [one_mul,neg_mul]

theorem solve (u v x y : K) :
    u*(u*x + -(v*y)) + v*(u*y + -(v*x)) = (u*u + -(v*v))*x := by
    rw [left_distrib,left_distrib v,mul_neg,mul_neg,← mul_assoc,← mul_assoc u v,
        ← mul_assoc v u,← mul_assoc v v,mul_comm u v,right_distrib,neg_mul,add_assoc,
        ← add_assoc (-(v*u*y)),neg_add_cancel,zero_add]

theorem basis (w : K × K) :
    ∃ x y : K, A p (S p x (W o (shape b false))) (S p y (W o (shape b true))) = W o w := by
    have hp := PaperFO6Seam.beta_square_positive b
    obtain ⟨k,hk⟩ := TreeR.exists_inv_of_apart (Or.inr (TreeR.mul_pos hp hp))
    let x := k * (q*w.1 + -((a*q)*w.2))
    let y := k * (q*w.2 + -((a*q)*w.1))
    have co (u v : K) :
        (k*(q*u + -((a*q)*v)))*q + (k*(q*v + -((a*q)*u)))*(a*q) = u := by
        rw [mul_assoc,mul_assoc k _ (a*q),← left_distrib,mul_comm _ q,mul_comm _ (a*q),
            solve,pulse_det,← mul_assoc,mul_comm k,hk,one_mul]
    have hx : x*q + y*(a*q) = w.1 := co w.1 w.2
    have hy : x*(a*q) + y*q = w.2 := (add_comm _ _).trans (co w.2 w.1)
    refine ⟨x,y,?_⟩
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [shape,Bool.false_eq_true,ite_true,ite_false,write,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right]
    rw [left_distrib,left_distrib y,← mul_assoc x q,← mul_assoc x (a*q),← mul_assoc y (a*q),← mul_assoc y q,
        add_add_add_comm,← right_distrib (x*q),← right_distrib (x*(a*q)),hx,hy]

structure Invariant (P : V p → Prop) : Prop where
    zero : P (Z p)
    add : ∀ {x y}, P x → P y → P (A p x y)
    scale : ∀ u, ∀ {x}, P x → P (S p u x)
    forth : ∀ {x}, P x → P (F x)
    back : ∀ {x}, P x → P (G x)
    closed : ∀ {x : TreeN → V p} {y}, (∀ n, P (x n)) → OmegaHaarCompletionConverges p x y → P y

variable {p c b t weak} {P : V p → Prop}

theorem Invariant.fresh (h : Invariant p c b t weak P) (ht : (𝟙+r)*t=𝟙)
    (hm : ∀ d, P (M d)) (w : K × K) : P (W o w) := by
    have hu (d : Bool) : P (W o (shape b d)) := by
        have hp := h.add (h.scale (-r) (hm (follow weak d))) (h.forth (hm d))
        rw [on_ray p c b t ht] at hp
        have cancel_left (x y : V p) : A p (S p (-r) x) (A p (S p r x) y) = y := by
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                neg_mul,← add_assoc,neg_add_cancel,zero_add]
        rw [cancel_left] at hp
        exact hp
    obtain ⟨x,y,he⟩ := basis p c b w
    rw [← he]
    exact h.add (h.scale x (hu false)) (h.scale y (hu true))

theorem Invariant.translates (h : Invariant p c b t weak P)
    (hw : ∀ w, P (W o w)) (i j : TreeN) (w : K × K) : P (translate p c b t weak i j w) := by
    induction j with
    | nil =>
        change P (W i w)
        induction i with
        | nil => exact hw w
        | cons e i ih =>
            cases e
            have hh := h.forth ih
            rw [fly] at hh
            exact hh
    | cons e j ih =>
        cases e
        exact h.back ih

theorem Invariant.approx (h : Invariant p c b t weak P)
    (hw : ∀ w, P (W o w)) (first : Bool) (n : TreeN) : P (pastSum p c b t weak first n) := by
    induction n with
    | nil => exact h.zero
    | cons e n ih => exact h.add (h.scale _ (h.translates hw _ _ _)) ih

theorem Invariant.equivalence (h : Invariant p c b t weak P) (ht : (𝟙+r)*t=𝟙) :
    (∀ d, P (M d)) ↔ ∀ w, P (W o w) := by
    refine ⟨h.fresh ht,?_⟩
    intro hw first
    apply h.closed _ (reconstruction p c b t weak ht first)
    intro n
    rw [finite_sum p c b t weak ht]
    exact h.approx hw first n

variable (p c b t weak)

def span (starts : V p → Prop) (x : V p) : Prop :=
    ∀ P : V p → Prop, Invariant p c b t weak P → (∀ y, starts y → P y) → P x

def memorySpan := span p c b t weak (fun y => ∃ d, y = M d)
def pulseSpan := span p c b t weak (fun y => ∃ w, y = W o w)

theorem span_iff (ht : (𝟙+r)*t=𝟙) (x : V p) :
    memorySpan p c b t weak x ↔ pulseSpan p c b t weak x := by
    constructor
    · intro hm T hT hw
      apply hm T hT
      rintro _ ⟨d,rfl⟩
      exact (hT.equivalence ht).mpr (fun w => hw _ ⟨w,rfl⟩) d
    · intro hw T hT hm
      apply hw T hT
      rintro _ ⟨w,rfl⟩
      exact (hT.equivalence ht).mp (fun d => hm _ ⟨d,rfl⟩) w

theorem inside (ht : (𝟙+r)*t=𝟙) (i j : TreeN) (w : K × K) :
    memorySpan p c b t weak (translate p c b t weak i j w) := by
    rw [span_iff p c b t weak ht]
    intro T hT hw
    exact hT.translates (fun v => hw _ ⟨v,rfl⟩) i j w

end CNNA.OrbitShift
