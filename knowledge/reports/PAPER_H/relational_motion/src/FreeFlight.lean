import SixArmReadout
import OmegaTransfer

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.SixArm
namespace CNNA.FreeFlight

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord

def tick (n : TreeN) : F := ofQ (natCast n : QStar)
def sq (x : F) : F := x*x

theorem tick_add (m n : TreeN) : tick (m+n) = tick m + tick n := by
    unfold tick
    rw [TOField.natCast_add,ofQ_add]

def channel (p : N) (c : Site) (x : V p) (d : Bool) (j : TreeN) : F :=
    omegaHaarCompletion_energy p (project p c x j d)

section Transport
variable (p : N) (c : Site) (b : TreeN) (z : C) (hz : r173RotationUnit z)
include hz

theorem translated (x : V p) (n j : TreeN) :
        tape p c (path p c b z x n) (n+j) = tape p c x j := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change tape p c (step p c b z (path p c b z x n)) (s (n+j)) = _
        rw [retained p c b z hz,ih]

theorem transported (x : V p) (d : Bool) (n j : TreeN) :
        channel p c (path p c b z x n) d (n+j) = channel p c x d j := by
    unfold channel
    cases d
    · rw [(scores p c _ _).1,(scores p c x _).1,translated p c b z hz]
    · rw [(scores p c _ _).2,(scores p c x _).2,translated p c b z hz]

end Transport

abbrev Profile := TreeN → F
def total (L : List TreeN) (f : Profile) : F := sumRL L f
def first (L : List TreeN) (f : Profile) : F := sumRL L (fun j => tick j*f j)
def second (L : List TreeN) (f : Profile) : F := sumRL L (fun j => sq (tick j)*f j)
def shifted (L : List TreeN) (f : Profile) (n : TreeN) : F := sumRL L (fun j => tick (n+j)*f j)
def squaredShift (L : List TreeN) (f : Profile) (n : TreeN) : F := sumRL L (fun j => sq (tick (n+j))*f j)

theorem shift_first (L : List TreeN) (f : Profile) (n : TreeN) :
        shifted L f n = first L f + tick n*total L f := by
    unfold shifted first total
    rw [← sumRL_mul_left,← sumRL_add]
    apply sumRL_congr
    intro j _
    rw [tick_add,right_distrib,add_comm]

theorem shift_second (L : List TreeN) (f : Profile) (n : TreeN) :
        squaredShift L f n = second L f+(tick n+tick n)*first L f+sq (tick n)*total L f := by
    unfold squaredShift second first total
    rw [← sumRL_mul_left,← sumRL_mul_left,← sumRL_add,← sumRL_add]
    apply sumRL_congr
    intro j _
    rw [tick_add]
    let T := PE.var o
    let X := PE.var (s o)
    let W := PE.var (s (s o))
    exact polyCheck_sound (lookup [tick n,tick j,f j]) (show polyCheck
        ((T+X)*(T+X)*W) (X*X*W+(T+T)*(X*W)+T*T*W) = true from by decide +kernel)

def energy (L : List TreeN) (f g : Profile) : F := total L f+total L g
def current (L : List TreeN) (f g : Profile) : F := total L f+ -total L g
def offset (L : List TreeN) (f g : Profile) : F := first L f+ -first L g
def radial (L : List TreeN) (f g : Profile) : F := first L f+first L g
def originSq (L : List TreeN) (f g : Profile) : F := second L f+second L g

section Observed
variable (p : N) (c : Site) (b : TreeN) (z : C) (x : V p) (L : List TreeN)

def observedFirst (n : TreeN) : F :=
    first (L.map (fun j => n+j)) (channel p c (path p c b z x n) false) +
    -first (L.map (fun j => n+j)) (channel p c (path p c b z x n) true)
def observedSecond (n : TreeN) : F :=
    second (L.map (fun j => n+j)) (channel p c (path p c b z x n) false) +
    second (L.map (fun j => n+j)) (channel p c (path p c b z x n) true)

local notation "f" => channel p c x false
local notation "g" => channel p c x true
variable (hz : r173RotationUnit z)
include hz

theorem band_values (d : Bool) (n : TreeN) :
        let v := channel p c (path p c b z x n) d
        let u := channel p c x d
        let l := L.map (fun j => n+j)
        total l v = total L u ∧ first l v = shifted L u n ∧ second l v = squaredShift L u n := by
    dsimp only
    induction L with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons j L ih =>
        obtain ⟨he,hf,hs⟩ := ih
        simp only [List.map_cons,total,first,second,shifted,squaredShift,sumRL] at he hf hs ⊢
        rw [transported p c b z hz x d n j,he,hf,hs]
        exact ⟨rfl,rfl,rfl⟩

theorem drift (n : TreeN) :
        observedFirst p c b z x L n = offset L f g+tick n*current L f g := by
    unfold observedFirst offset current
    rw [(band_values p c b z x L hz false n).2.1,(band_values p c b z x L hz true n).2.1,
        shift_first,shift_first,neg_add,add_add_add_comm,left_distrib,mul_neg]

theorem spread (n : TreeN) :
        observedSecond p c b z x L n = originSq L f g+(tick n+tick n)*radial L f g+sq (tick n)*energy L f g := by
    unfold observedSecond originSq radial energy
    rw [(band_values p c b z x L hz false n).2.2,(band_values p c b z x L hz true n).2.2,
        shift_second,shift_second,add_add_add_comm,add_add_add_comm (second L _),← left_distrib,← left_distrib]

theorem between (n m : TreeN) :
        observedFirst p c b z x L m + -observedFirst p c b z x L n =
        (tick m + -tick n)*current L f g := by
    rw [drift p c b z x L hz,drift p c b z x L hz,neg_add,add_add_add_comm,
        add_neg_cancel,zero_add,right_distrib,neg_mul]

theorem unsigned_drift (n : TreeN) :
        radial (L.map (fun j => n+j)) (channel p c (path p c b z x n) false)
            (channel p c (path p c b z x n) true) = radial L f g+tick n*energy L f g := by
    unfold radial energy
    rw [(band_values p c b z x L hz false n).2.1,(band_values p c b z x L hz true n).2.1,
        shift_first,shift_first,add_add_add_comm,← left_distrib]

theorem drift_current (n : TreeN) :
        current (L.map (fun j => n+j)) (channel p c (path p c b z x n) false)
            (channel p c (path p c b z x n) true) = current L f g := by
    unfold current
    rw [(band_values p c b z x L hz false n).1,(band_values p c b z x L hz true n).1]

def separateReads (m n : TreeN) : F :=
    first (L.map (fun j => m+j)) (channel p c (path p c b z x m) false) +
    -first (L.map (fun j => n+j)) (channel p c (path p c b z x n) true)

theorem asynchronous (m n : TreeN) :
        separateReads p c b z x L m n = offset L f g+(tick m*total L f+ -(tick n*total L g)) := by
    unfold separateReads offset
    rw [(band_values p c b z x L hz false m).2.1,(band_values p c b z x L hz true n).2.1,
        shift_first,shift_first,neg_add,add_add_add_comm]

theorem apparent_motion (m n : TreeN) (eq : total L f = total L g) :
        current L f g = 𝟘 ∧ separateReads p c b z x L m n =
        offset L f g+(tick m+ -tick n)*total L g := by
    rw [asynchronous p c b z x L hz,current,eq,add_neg_cancel,right_distrib,neg_mul]
    exact ⟨rfl,rfl⟩

end Observed

def four : F := (𝟙+𝟙)*(𝟙+𝟙)

theorem cone (a b : F) : sq (a+b)+ -sq (a+ -b) = four*(a*b) := by
    let A := PE.var o
    let B := PE.var (s o)
    let T := PE.one+PE.one
    exact polyCheck_sound (lookup [a,b]) (show polyCheck
        ((A+B)*(A+B)+ -((A+ -B)*(A+ -B))) (T*T*(A*B)) = true from by decide +kernel)

def scatter (E M Q : F) : F := E*Q+ -sq M

theorem scatter_rule (e j m q h t : F) :
        scatter e (m+t*j) (q+(t+t)*h+sq t*e) =
        scatter e m q + (t+t)*(e*h+ -(m*j))+sq t*(sq e+ -sq j) := by
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let H := PE.var (s (s (s (s o))))
    let T := PE.var (s (s (s (s (s o)))))
    exact polyCheck_sound (lookup [e,j,m,q,h,t]) (show polyCheck
        (A*(Y+(T+T)*H+T*T*A)+ -((X+T*B)*(X+T*B)))
        ((A*Y+ -(X*X))+(T+T)*(A*H+ -(X*B))+T*T*(A*A+ -(B*B))) = true from by decide +kernel)

theorem radial_cross (a b h k : F) :
        (a+b)*(h+k)+ -((h+ -k)*(a+ -b)) = (a*k+b*h)+(a*k+b*h) := by
    let A := PE.var o
    let B := PE.var (s o)
    let H := PE.var (s (s o))
    let K := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [a,b,h,k]) (show polyCheck
        ((A+B)*(H+K)+ -((H+ -K)*(A+ -B))) ((A*K+B*H)+(A*K+B*H)) = true from by decide +kernel)

def mixed (L : List TreeN) (f g : Profile) : F := total L f*first L g+total L g*first L f
def initialSpread (L : List TreeN) (f g : Profile) : F :=
    scatter (energy L f g) (offset L f g) (originSq L f g)

theorem tick_nonneg (n : TreeN) : 𝟘 ≤ tick n := by
    unfold tick
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.natCast_nonneg n)

theorem channel_nonneg (p : N) (c : Site) (x : V p) (d : Bool) (k : TreeN) :
        𝟘 ≤ channel p c x d k := by
    unfold channel
    cases d
    · rw [(scores p c x k).1]
      exact c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)
    · rw [(scores p c x k).2]
      exact c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)

theorem first_nonneg (L : List TreeN) (f : Profile) (hf : ∀ k, 𝟘 ≤ f k) : 𝟘 ≤ first L f :=
    sumRL_nonneg L (fun k _ => c109_mul_nonneg (tick_nonneg k) (hf k))

section Width
variable (p : N) (c : Site) (b : TreeN) (z : C) (x : V p) (L : List TreeN)
local notation "f" => channel p c x false
local notation "g" => channel p c x true
def width (n : TreeN) : F :=
    scatter (energy L f g) (observedFirst p c b z x L n) (observedSecond p c b z x L n)

variable (hz : r173RotationUnit z)
include hz

theorem width_growth (n : TreeN) :
        width p c b z x L n = initialSpread L f g +
        (tick n+tick n)*(mixed L f g+mixed L f g)+sq (tick n)*(four*(total L f*total L g)) := by
    rw [width,drift p c b z x L hz,spread p c b z x L hz,scatter_rule,energy,offset,current,radial,
        radial_cross,cone]
    rfl

theorem ballistic_lower (n : TreeN) :
        initialSpread L f g+sq (tick n)*(four*(total L f*total L g)) ≤ width p c b z x L n := by
    have h₁ : 𝟘 ≤ total L f := sumRL_nonneg L (fun k _ => channel_nonneg p c x false k)
    have h₂ : 𝟘 ≤ total L g := sumRL_nonneg L (fun k _ => channel_nonneg p c x true k)
    have hm : 𝟘 ≤ mixed L f g := c109_add_nonneg
        (c109_mul_nonneg h₁ (first_nonneg L g (channel_nonneg p c x true)))
        (c109_mul_nonneg h₂ (first_nonneg L f (channel_nonneg p c x false)))
    have hh := TreeR.add_le_add_left (initialSpread L f g)
        (c109_mul_nonneg (c109_add_nonneg (tick_nonneg n) (tick_nonneg n)) (c109_add_nonneg hm hm))
    rw [add_zero] at hh
    rw [width_growth p c b z x L hz]
    exact TreeR.add_le_add_right _ hh

end Width

theorem load_response (a b u v : F) :
        (a+b)*((u+a)+ -(v+b))+ -((u+a+(v+b))*(a+ -b)) = (b*u+ -(a*v))+(b*u+ -(a*v)) := by
    let A := PE.var o
    let B := PE.var (s o)
    let U := PE.var (s (s o))
    let W := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [a,b,u,v]) (show polyCheck
        ((A+B)*((U+A)+ -(W+B))+ -((U+A+(W+B))*(A+ -B)))
        ((B*U+ -(A*W))+(B*U+ -(A*W))) = true from by decide +kernel)

theorem marked_response (j : TreeN) (L : List TreeN) (f g : Profile) :
        energy L f g*current (j::L) f g+ -(energy (j::L) f g*current L f g) =
        (total L g*f j+ -(total L f*g j))+(total L g*f j+ -(total L f*g j)) :=
    load_response (total L f) (total L g) (f j) (g j)

theorem directed_cost (a b u : F) :
        (a+b)*((u+a)+ -b)+ -((u+a+b)*(a+ -b)) = b*u+b*u := by
    have hh := load_response a b u 𝟘
    rw [zero_add,mul_zero,neg_zero,add_zero] at hh
    exact hh

theorem isotropic_at_rest (a u : F) : (u+a)+ -(u+a) = 𝟘 :=
    add_neg_cancel _

theorem load_invariant (a b u v : F) :
        (sq ((u+a)+(v+b))+ -sq ((u+a)+ -(v+b))) =
            (sq (a+b)+ -sq (a+ -b))+four*(u*b+v*a+u*v) := by
    rw [cone,cone,← left_distrib]
    apply congrArg (fun t => four*t)
    let A := PE.var o
    let B := PE.var (s o)
    let U := PE.var (s (s o))
    let W := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [a,b,u,v]) (show polyCheck
        ((U+A)*(W+B)) (A*B+(U*B+W*A+U*W)) = true from by decide +kernel)

def twoSlots : List TreeN := [o,s o]
def pairState (p : N) (b : TreeN) (v : C) : V p :=
    path p six b (JointStep.rotor b) (prepare p six v) (s (s o))

theorem total_pair (p : N) (c : Site) (x : V p) :
        total twoSlots (channel p c x false) =
            JointStep.tally JointStep.plus (s (s o)) (tape p c x) ∧
        total twoSlots (channel p c x true) =
            JointStep.tally JointStep.minus (s (s o)) (tape p c x) := by
    unfold total twoSlots channel
    simp only [sumRL,(scores p c x o).1,(scores p c x (s o)).1,(scores p c x o).2,
        (scores p c x (s o)).2]
    exact ⟨rfl,rfl⟩

theorem native_spreading_coefficient (p : N) (b : TreeN) (v : C) (hv : r173RotationUnit v) :
        let x := pairState p b v
        𝟘 < four*(total twoSlots (channel p six x false)*total twoSlots (channel p six x true)) := by
    dsimp only
    rw [(total_pair p six _).1,(total_pair p six _).2]
    have h₁ := TreeR.add_le_add_left (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [add_zero] at h₁
    have hp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one h₁
    exact TreeR.mul_pos (TreeR.mul_pos hp hp) (native_two_forever p b v hv o)

end CNNA.FreeFlight
