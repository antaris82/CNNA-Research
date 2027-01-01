import Shared
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Pulse
open CNNA.Return CNNA.Return.Port
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "L" => ffLateralLimit
variable (p : N)
def incoming (j : Port) (n : TreeN) := ffLateralIn p (g j) n
theorem home (j : Port) (n : TreeN) : P p (cut j) (incoming p j n) = incoming p j n :=
    liftCut p (sub j).2.1 (show P p (AutoPhase.inlet (g j)) (incoming p j n) = _ from
        ff_buffer_read_same p (g j).node (g j).arity (g j).inlet n)
theorem cross (j l : Port) (m n : TreeN) :
    B p (out p j m) (incoming p l n) = 𝟘 := by
    by_cases h : j = l
    · subst l
      have f : P p (AutoPhase.inlet (g j)) (incoming p j n) = incoming p j n :=
          ff_buffer_read_same p (g j).node (g j).arity (g j).inlet n
      rw [← arm p j m,← f]
      apply omegaHaarCompletion_reminimize_disjoint_pair_zero
      cases j <;> apply r188SeparatedCones_disjoint
      · exact omega_distinct_child_cones o (g a).node o (s o) (by decide)
      · exact omega_distinct_child_cones o (g b).node o (s o) (by decide)
      · exact omega_distinct_child_cones o (g ext).node o (s o) (by decide)
    exact apart p h (housed p j m) (home p l n)
def move (v : H p) := L p (g a) false (L p (g b) false (L p (g ext) false v))
def step (v : H p) := move p (Shared.collide p v)
theorem iso (v w : H p) : B p (step p v) (step p w) = B p v w := by
    unfold step move
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair]
    exact ff_outlet_rank_pair p _ _ _ _ (Shared.norm p)
theorem off {j l : Port} (h : j ≠ l) {v : H p} (q : P p (cut l) v = v) :
    L p (g j) false v = v := by
    apply ff_lateral_limit_off_bank
    intro n
    exact ⟨apart p h (housed p j n) q,apart p h (home p j n) q⟩
theorem route (j : Port) (v w : H p) (f : P p (cut j) v = v)
    (q : P p (cut j) w = w) (r : L p (g j) false v = w) : move p v = w := by
    unfold move
    cases j
    · rw [off p (j:=ext) (by decide) f,off p (j:=b) (by decide) f,r]
    · rw [off p (j:=ext) (by decide) f,r,off p (j:=a) (by decide) q]
    · rw [r,off p (j:=b) (by decide) q,off p (j:=a) (by decide) q]
theorem load (j : Port) : move p (incoming p j o) = out p j o :=
    route p j _ _ (home p j o) (housed p j o) (ff_lateral_limit_arrows p (g j) o).1
theorem advance (j : Port) (n : TreeN) : move p (out p j n) = out p j (s n) :=
    route p j _ _ (housed p j n) (housed p j (s n)) (ff_lateral_limit_arrows p (g j) n).2.1
theorem feed : move p (incoming p ext (s o)) = incoming p ext o :=
    route p ext _ _ (home p ext (s o)) (home p ext o) (ff_lateral_limit_arrows p (g ext) o).2.2.1
def mix (v w z : H p) (x y u : R) := A p (A p (S p x v) (S p y w)) (S p u z)
def start := mix p (incoming p a o) (incoming p b o) (incoming p ext (s o))
def live := mix p (out p a o) (out p b o) (incoming p ext o)
def drain (n : TreeN) := mix p (out p a (s n)) (out p b (s n)) (out p ext n)
def k (x y u : R) := Shared.kappa * (x+y+u)
theorem transport (v w z : H p) (x y u : R) :
    move p (mix p v w z x y u) = mix p (move p v) (move p w) (move p z) x y u := by
    simp only [move,mix,ff_lateral_limit_add,ff_lateral_limit_scale]
theorem first (x y u : R) : step p (start p x y u) = live p x y u := by
    have d : B p (incoming p ext o) (incoming p ext (s o)) = 𝟘 :=
        (Shared.gram p).2 _ _ (by decide)
    have h : B p (Shared.axis p) (start p x y u) = 𝟘 := by
        unfold Shared.axis start mix
        change B p (A p (A p _ _) (incoming p ext o)) _ = _
        simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,cross,d,
            apart p (by decide) (home p ext o) (home p a o),
            apart p (by decide) (home p ext o) (home p b o),mul_zero,add_zero]
    rw [step,Shared.collide,ff_outlet_rank_pass p _ _ _ h,start,transport,load,load,feed]
    rfl
theorem convert (x y u : R) :
    Shared.collide p (live p x y u) = live p (x + -k x y u) (y + -k x y u) (u + -k x y u) := by
    have e : B p (Shared.axis p) (live p x y u) = x+y+u := by
        have f := (omegaHaarCompletion_pair_comm p _ _).trans (Shared.ai p).1
        have h := (omegaHaarCompletion_pair_comm p _ _).trans (Shared.ai p).2.1
        have t : B p (Shared.axis p) (incoming p ext o) = 𝟙 :=
            (omegaHaarCompletion_pair_comm p _ _).trans (Shared.ai p).2.2
        simp only [live,mix,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            f,h,t,mul_one]
    apply omegaHaarCompletion_pair_ext
    intro z
    rw [Shared.collide,ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,e]
    have r : Shared.inlet p o = incoming p ext o := rfl
    simp only [live,mix,Shared.axis,r,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,k,right_distrib,left_distrib,neg_mul,neg_add]
    rw [add_add_add_comm,add_add_add_comm (x * _) (y * _)]
theorem second (x y u : R) :
    step p (live p x y u) = drain p o (x + -k x y u) (y + -k x y u) (u + -k x y u) := by
    rw [step,convert,live,transport,advance,advance,load]
    rfl
theorem lanes (j l : Port) (m n : TreeN) (h : m ≠ n) :
    B p (out p j m) (out p l n) = 𝟘 := by
    by_cases f : j = l
    · subst l
      exact (ff_buffer_arm_gram p (g j).node (g j).arity (g j).out).2 m n h
    exact apart p f (housed p j m) (housed p l n)
theorem empty (j : Port) (h : j ≠ ext) (m n : TreeN) (d : m ≠ s n) (x y u : R) :
    B p (out p j m) (drain p n x y u) = 𝟘 := by
    simp only [drain,mix,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        lanes p j a m (s n) d,lanes p j b m (s n) d,
        apart p h (housed p j m) (housed p ext n),mul_zero,add_zero]
theorem reset (j : Port) (h : j ≠ ext) (n : TreeN) (x y u : R) :
    Shared.read p j (drain p n x y u) = 𝟘 ∧
    B p (out p j (s o)) (drain p (s n) x y u) = 𝟘 :=
    ⟨empty p j h o n (by intro e; cases e) x y u,
     empty p j h (s o) (s n) (by intro e; cases e) x y u⟩
theorem travel (n : TreeN) (x y u : R) : step p (drain p n x y u) = drain p (s n) x y u := by
    have r : Shared.inlet p o = incoming p ext o := rfl
    have t : B p (incoming p ext o) (drain p n x y u) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm]
        simp only [drain,mix,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            cross,mul_zero,add_zero]
    have f : B p (Shared.axis p) (drain p n x y u) = 𝟘 := by
        rw [Shared.axis,r,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
            empty p a (by decide) o n (by intro e; cases e),
            empty p b (by decide) o n (by intro e; cases e),t,add_zero,add_zero]
    rw [step,Shared.collide,ff_outlet_rank_pass p _ _ _ f,drain,transport,advance,advance,advance]
    rfl
theorem readings (n : TreeN) (x y u : R) :
    B p (out p a (s n)) (drain p n x y u) = x ∧
    B p (out p b (s n)) (drain p n x y u) = y ∧
    B p (out p ext n) (drain p n x y u) = u := by
    have f (j l : Port) (m k' : TreeN) (h : j ≠ l) :=
        apart p h (housed p j m) (housed p l k')
    simp only [drain,mix,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        f a b (s n) (s n) (by decide),f b a (s n) (s n) (by decide),
        f a ext (s n) n (by decide),f b ext (s n) n (by decide),
        f ext a n (s n) (by decide),f ext b n (s n) (by decide),
        unit,mul_one,mul_zero,zero_add,add_zero,and_self]
theorem budget (n : TreeN) (x y u : R) :
    B p (drain p n x y u) (drain p n x y u) = x*x+y*y+u*u := by
    have f := readings p n x y u
    conv => lhs; arg 2; unfold drain mix
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,f.1,f.2.1,f.2.2]
theorem blank (j : Port) (m : TreeN) (x y u : R) :
    B p (out p j m) (start p x y u) = 𝟘 := by
    simp only [start,mix,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cross,mul_zero,add_zero]
theorem loaded (x y u : R) :
    Shared.read p a (live p x y u) = x ∧ Shared.read p b (live p x y u) = y ∧
    Shared.input p (live p x y u) = u := by
    have r : Shared.inlet p o = incoming p ext o := rfl
    have t (j : Port) := (omegaHaarCompletion_pair_comm p _ _).trans (cross p j ext o o)
    have v : B p (incoming p ext o) (incoming p ext o) = 𝟙 := (Shared.gram p).1 o
    simp only [Shared.read,Shared.input,r,live,mix,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,cross,unit,Shared.ab,t,v,
        apart p (by decide) (housed p b o) (housed p a o),mul_one,mul_zero,zero_add,add_zero,and_self]
theorem twoSteps (x y u : R) :
    step p (step p (start p x y u)) =
    drain p o (x + -k x y u) (y + -k x y u) (u + -k x y u) := by
    rw [first,second]
theorem same (x u : R) :
    B p (out p a (s o)) (step p (step p (start p x x u))) =
    B p (out p b (s o)) (step p (step p (start p x x u))) := by
    rw [twoSteps,(readings p _ _ _ _).1,(readings p _ _ _ _).2.1]
theorem opposite (x : R) :
    step p (step p (start p x (-x) 𝟘)) = drain p o x (-x) 𝟘 := by
    rw [twoSteps,k,add_neg_cancel,add_zero,mul_zero,neg_zero,add_zero,add_zero,add_zero]
def twice (x : R) := (𝟙+𝟙)*x
def thrice (x : R) := ((𝟙+𝟙)+𝟙)*x
theorem lone (x : R) :
    step p (step p (start p (thrice x) 𝟘 𝟘)) = drain p o x (-(twice x)) (-(twice x)) := by
    rw [twoSteps,k,add_zero,add_zero,thrice,← mul_assoc,Shared.gain,zero_add,
        right_distrib (𝟙+𝟙) 𝟙 x,one_mul,add_comm ((𝟙+𝟙)*x),add_assoc,add_neg_cancel,add_zero]
    rfl
theorem phase (x : R) :
    step p (step p (start p (twice x) (-(twice x)) (thrice x))) =
        drain p o 𝟘 (-(twice x) + -(twice x)) x ∧
    step p (step p (start p (twice x) (-(twice x)) (-(thrice x)))) =
        drain p o (twice x + twice x) 𝟘 (-x) := by
    have f : Shared.kappa * thrice x = twice x := by rw [thrice,← mul_assoc,Shared.gain]; rfl
    have h : thrice x + -(twice x) = x := by
        rw [thrice,twice,right_distrib,one_mul,add_comm ((𝟙+𝟙)*x),add_assoc,add_neg_cancel,add_zero]
    have t := congrArg (fun z : R => -z) h
    change -(thrice x + -(twice x)) = -x at t
    rw [neg_add,neg_neg] at t
    constructor
    · rw [twoSteps,k,add_neg_cancel,zero_add,f,add_neg_cancel,h]
    · rw [twoSteps,k,add_neg_cancel,zero_add,mul_neg,f,neg_neg,add_comm (-(twice x)) (twice x),
          add_neg_cancel,t]
theorem background (x : R) :
    step p (step p (start p 𝟘 𝟘 (thrice x))) = drain p o (-(twice x)) (-(twice x)) x := by
    rw [twoSteps,k,zero_add,zero_add,zero_add,thrice,← mul_assoc,Shared.gain,
        right_distrib (𝟙+𝟙) 𝟙 x,one_mul,add_comm ((𝟙+𝟙)*x),add_assoc,add_neg_cancel,add_zero]
    rfl
theorem cancellation (x y u : R) :
    B p (out p a (s o)) (step p (step p (start p x y u))) = 𝟘 ↔ x = k x y u := by
    rw [twoSteps,(readings p _ _ _ _).1]
    constructor
    · intro h
      have f := congrArg (fun z : R => z + k x y u) h
      change x + -k x y u + k x y u = 𝟘 + k x y u at f
      rw [add_assoc,add_comm (-k x y u),add_neg_cancel,add_zero,zero_add] at f
      exact f
    · intro h
      exact (congrArg (fun z : R => z + -k x y u) h).trans (add_neg_cancel _)
end CNNA.Pulse
