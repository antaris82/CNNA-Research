import Phase3_0255.CR20b40093MarkSpan
import Phase3_0254.CR53d36368PortHolonomy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MarkSpan CNNA.OrbitShift

namespace CNNA.MarkDynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "R" => r73HaarSqDist
local notation "I" => UnaryPath.iterate
local notation "M" => r173MarkingB
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable (p : N)

def isom (f : V p → V p) := ∀ x y, B p (f x) (f y) = B p x y

theorem distance (f : V p → V p) (h : isom p f) (x y : V p) :
    R p (f x) (f y) = R p x y := by
    rw [MarkGap.sq,MarkGap.sq p x y,h,h,h]

theorem continuous (f : V p → V p) (h : isom p f) (xs : TreeN → V p) (x : V p)
    (hx : OmegaHaarCompletionConverges p xs x) :
    OmegaHaarCompletionConverges p (fun n => f (xs n)) (f x) := by
    intro k
    obtain ⟨j,hj⟩ := MarkSpan.radius p _ _ hx k
    refine ⟨j,fun n hn => finite_test p _ _ k ?_⟩
    rw [distance p f h]
    have e := (hj n hn).1
    rw [zero_add] at e
    exact e

theorem separate (x y : V p)
    (h : ∀ v c n, B p x (M p v c (mark c n)) = B p y (M p v c (mark c n))) : x = y := by
    have e (w : V p) : B p (omegaHaarCompletion_difference p x y) w = 𝟘 := by
        apply MarkSpan.total p (fun t => B p (omegaHaarCompletion_difference p x y) t = 𝟘)
        · exact omegaHaarCompletion_pair_zero_right p _
        · intro a b ha hb
          rw [omegaHaarCompletion_pair_add_right,ha,hb,zero_add]
        · intro u a ha
          rw [omegaHaarCompletion_pair_scale_right,ha,mul_zero]
        · intro xs z hz h'
          exact p3f_pair_zero_of_strong_limit p _ _ _ h' hz
        · intro v c n
          rw [omegaHaarCompletion_pair_difference_left,h,add_neg_cancel]
    exact (omegaHaarCompletion_difference_zero_iff p x y).mp
      ((omegaHaarCompletion_pair_definite p _).mp (e _))

structure Action (f : V p → V p) : Prop where
    preserves : isom p f
    add : ∀ x y, f (A p x y) = A p (f x) (f y)
    scale : ∀ t x, f (S p t x) = S p t (f x)

theorem Action.zero {f : V p → V p} (h : Action p f) : f (Z p) = Z p := by
    have e := h.scale 𝟘 (Z p)
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at e
    exact e

theorem Action.compose {f g : V p → V p} (hf : Action p f) (hg : Action p g) :
    Action p (fun x => f (g x)) := by
    exact ⟨fun x y => (hf.preserves _ _).trans (hg.preserves x y),
        fun x y => (congrArg f (hg.add x y)).trans (hf.add _ _),
        fun u x => (congrArg f (hg.scale u x)).trans (hf.scale _ _)⟩

def table (f : V p → V p) (v w : N) (i j k l : TreeN) :=
    B p (f (M p v i (mark i k))) (M p w j (mark j l))

theorem test {f g : V p → V p} (hf : Action p f) (hg : Action p g) :
    table p f = table p g ↔ f = g := by
    refine ⟨fun h => ?_,fun h => congrArg (table p) h⟩
    funext x
    apply MarkSpan.total p (fun t => f t = g t)
    · exact (hf.zero p).trans (hg.zero p).symm
    · intro a b ha hb
      rw [hf.add,hg.add,ha,hb]
    · intro u a ha
      rw [hf.scale,hg.scale,ha]
    · intro xs z hz h'
      have e := continuous p f hf.preserves xs z h'
      rw [show (fun n => f (xs n)) = (fun n => g (xs n)) from funext hz] at e
      exact omegaHaarCompletion_limit_unique p _ _ _ e (continuous p g hg.preserves xs z h')
    · intro v i k
      apply separate
      intro w j l
      exact congrArg (fun T => T v w i j k l) h

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak

theorem intertwines (ht : (𝟙+r)*t=𝟙) {f : V p → V p} (hf : Action p f) :
    table p (fun x => f (F x)) = table p (fun x => F (f x)) ↔
      (∀ x, f (F x) = F (f x)) ∧ (∀ x, f (G x) = G (f x)) := by
    have hF : Action p F := ⟨MemoryLaw.pair p c b t ht weak,
        MemoryLaw.linear_add p c b t weak,MemoryLaw.linear_scale p c b t weak⟩
    rw [test p (hf.compose p hF) (hF.compose p hf)]
    constructor
    · intro e
      have h (x : V p) : f (F x) = F (f x) := congrFun e x
      refine ⟨h,fun x => ?_⟩
      have eq := congrArg G (h (G x))
      rw [(MemoryLaw.reversible p c b t ht weak x).2,
          (MemoryLaw.reversible p c b t ht weak (f (G x))).1] at eq
      exact eq.symm
    · exact fun h => funext h.1

theorem powers (f : V p → V p) (h : isom p f) (n : TreeN) : isom p (I f n) := by
    intro x y
    induction n with
    | nil => rfl
    | cons d n ih => exact (h _ _).trans ih

def move (i j : TreeN) (x : V p) := I G j (I F i x)

theorem stable (ht : (𝟙+r)*t=𝟙) (i j : TreeN) : isom p (move p c b t weak i j) :=
    fun x y => (powers p G (backward_pair p c b t weak ht) j _ _).trans
        (powers p F (MemoryLaw.pair p c b t ht weak) i x y)

theorem tracking (x : V p) (k : TreeN) :
    ∃ a n, ∀ (c : Ports) (b : TreeN) (t : K) (weak : Bool), (𝟙+cl104A b*cl104A b)*t=𝟙 →
      ∀ i j, let f := move p c b t weak i j
             let y := synthesis p x n (omegaEdgeExhaustion a)
             R p (f x) (f y) ≤ ofQ (eps k) ∧
             ∀ w, let u := B p w (f x) + -B p w (f y)
                  u*u ≤ B p w w * ofQ (eps k) := by
    obtain ⟨a,n,h⟩ := dense p x k
    refine ⟨a,n,?_⟩
    intro c b t weak ht i j f y
    have hd := distance p f (stable p c b t weak ht i j) x y
    have hb : R p (f x) (f y) ≤ ofQ (eps k) := by rw [hd]; exact h
    refine ⟨hb,fun w => ?_⟩
    have hw : 𝟘 ≤ B p w w := by
      rw [omegaHaarCompletion_pair_self]
      exact omegaHaarCompletion_energy_nonneg p w
    have hs := r61C_haarPair_cauchySchwarz p w (omegaHaarCompletion_difference p (f x) (f y))
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_self p
        (omegaHaarCompletion_difference p (f x) (f y))] at hs
    exact TreeR.le_trans hs (TreeR.mul_le_mul_of_nonneg_left hw hb)

end CNNA.MarkDynamics
