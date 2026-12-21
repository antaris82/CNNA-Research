import Phase3_0244.CL205GArmAlgebra
import Phase3_0244.CL205GCount

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "X" => ffLateralOut

variable {p : N} {g : FFLateralSite}

def clock (p : N) (g : FFLateralSite) : Op p g := ⟨number,number,number_symmetric⟩

local notation "T" => clock p g
local notation "U" => shift p g
local notation "V" => star (shift p g)
local notation "I" => unit p g

theorem clock_star : star T = T := rfl

theorem clock_first : (T).run (mode p g o) = nullvec p g := by
    apply read_injective
    change read (number (mode p g o)) = _
    rw [number_mode,nullvec_read]
    change S p (ofQ 𝟘) _ = _
    rw [ofQ_zero, omegaHaarCompletion_scale_zero]

theorem clock_forward : prod T U = sum U (prod U T) := by
    apply op_ext
    intro j
    let x := mode p g j
    change read (number (act (fun _ => 𝟙) false x)) =
        read (plus (act (fun _ => 𝟙) false x) (act (fun _ => 𝟙) false (number x)))
    rw [number_raise,plus_read,count_unit_read,count_unit_read]

theorem clock_backward : prod V T = sum V (prod T V) := by
    have h := congrArg star (clock_forward (p := p) (g := g))
    rw [star_prod,star_sum,star_prod,clock_star] at h
    exact h

theorem clock_unique (a : Op p g) (h0 : a.run (mode p g o) = nullvec p g)
    (hs : prod a U = sum U (prod U a)) : a = T := by
    apply op_ext
    intro j
    have go (k : TreeN) : a.run (mode p g k) = (T).run (mode p g k) := by
        induction k with
        | nil => exact h0.trans clock_first.symm
        | cons t k ih =>
            cases t
            change a.run (mode p g (s k)) = (T).run (mode p g (s k))
            rw [← shift_mode]
            change (prod a U).run (mode p g k) = (prod T U).run (mode p g k)
            rw [hs,clock_forward]
            exact congrArg (fun y => plus ((U).run (mode p g k)) ((U).run y)) ih
    rw [go]

def comm (a : Op p g) : Op p g := sum (prod T a) (scale (-𝟙) (prod a T))

theorem comm_pair (a : Op p g) (x y : Arm p g) :
    form ((comm a).run x) y = form ((T).run (a.run x)) y + -form (a.run ((T).run x)) y := by
    change B p (read (plus ((T).run (a.run x)) (stretch (-𝟙) (a.run ((T).run x))))) (read y) = _
    rw [plus_read,stretch_read,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,neg_mul,one_mul]
    rfl

theorem comm_leibniz (a b : Op p g) :
    comm (prod a b) = sum (prod (comm a) b) (prod a (comm b)) := by
    apply op_ext
    intro j
    apply omegaHaarCompletion_pair_ext p
    intro y
    unfold comm
    rw [prod_sum,prod_scale]
    dsimp only [sum,prod,scale]
    simp only [plus_read,stretch_read,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [add_assoc, ← add_assoc (-_),neg_add_cancel,zero_add]

theorem comm_on_shift : comm U = U := by
    unfold comm
    rw [clock_forward]
    apply op_ext
    intro j
    apply omegaHaarCompletion_pair_ext p
    intro y
    dsimp only [sum,scale]
    simp only [plus_read,stretch_read,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [add_assoc,add_neg_cancel,add_zero]

theorem clock_square : T = prod (liftUp p g (ffO6LadderWeight 𝟙))
        (star (liftUp p g (ffO6LadderWeight 𝟙))) := by
    apply op_ext
    intro j
    exact congrArg read (number_unit (mode p g j)).symm

theorem clock_nonneg (x : Arm p g) : 𝟘 ≤ form x ((T).run x) := by
    let a := star (liftUp p g (ffO6LadderWeight 𝟙))
    rw [clock_square]
    change 𝟘 ≤ form x (a.back (a.run x))
    rw [← a.adj]
    unfold form
    rw [omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg _ _

theorem comm_on_line (i j : TreeN) :
    comm (line p g i j) = scale (ffO6LadderCount i + -ffO6LadderCount j) (line p g i j) := by
    let c := ffO6LadderCount
    have e (k : TreeN) : (T).run (mode p g k) = stretch (c k) (mode p g k) := by
        apply read_injective
        rw [stretch_read]
        exact number_mode k
    apply op_ext
    intro k
    let x := mode p g k
    change read (plus ((T).run (stretch (form (mode p g j) x) (mode p g i)))
        (stretch (-𝟙) (stretch (form (mode p g j) ((T).run x)) (mode p g i)))) =
        read (stretch (c i + -c j) (stretch (form (mode p g j) x) (mode p g i)))
    change read (plus ((T).run (stretch (form (mode p g j) x) (mode p g i)))
        (stretch (-𝟙) (stretch (form (mode p g j) ((T).back x)) (mode p g i)))) = _
    rw [← (T).adj,run_scale,e i,e j]
    unfold form
    simp only [plus_read,stretch_read,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_scale_mul]
    rw [← omegaHaarCompletion_scale_add_scalar,right_distrib,neg_mul,one_mul,neg_mul,
        mul_comm _ (c i)]

structure State (f : Op p g → F) : Prop where
    norm : f I = 𝟙
    add : ∀ a b, f (sum a b) = f a + f b
    hom : ∀ r a, f (scale r a) = r*f a
    symm : ∀ a, f (star a) = f a
    pos : ∀ a, 𝟘 ≤ f (prod (star a) a)

theorem vacuum_state (p : N) (g : FFLateralSite) : State (vac (p := p) (g := g)) := by
    constructor
    · exact ff_o6_lateral_unit p g o
    · intro a b
      unfold vac form
      dsimp only [sum]
      rw [plus_read,omegaHaarCompletion_pair_add_right]
    · intro r a
      unfold vac form
      dsimp only [scale]
      rw [stretch_read,omegaHaarCompletion_pair_scale_right]
    · intro a
      change form (mode p g o) (a.back (mode p g o)) = _
      rw [← a.adj,form_comm]
      rfl
    · intro a
      change 𝟘 ≤ form (mode p g o) (a.back (a.run (mode p g o)))
      rw [← a.adj]
      unfold form
      rw [omegaHaarCompletion_pair_self]
      exact omegaHaarCompletion_energy_nonneg _ _

def Ground (f : Op p g → F) : Prop :=
    ∀ a : Op p g, f (prod (prod (star a) a) T) ≤ f (prod (star a) (prod T a))

theorem vacuum_ground (p : N) (g : FFLateralSite) : Ground (vac (p := p) (g := g)) := by
    intro a
    change form (mode p g o) ((prod (star a) a).run ((clock p g).run (mode p g o))) ≤
        form (mode p g o) (a.back ((clock p g).run (a.run (mode p g o))))
    rw [clock_first,run_null,← a.adj]
    have h : form (mode p g o) (nullvec p g) = 𝟘 := by
        unfold form
        rw [nullvec_read,omegaHaarCompletion_pair_zero_right]
    rw [h]
    exact clock_nonneg _

theorem vacuum_stationary (a : Op p g) : vac (comm a) = 𝟘 := by
    unfold vac
    rw [form_comm,comm_pair,(T).adj]
    change form (a.run (mode p g o)) ((T).run (mode p g o)) +
        -form (a.run ((T).run (mode p g o))) (mode p g o) = 𝟘
    rw [clock_first,run_null]
    unfold form
    rw [nullvec_read,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right,
        neg_zero,add_zero]

theorem ground_tail {f : Op p g → F} (h : State f) (hg : Ground f) : f (tail p g) = 𝟘 := by
    have hh := hg V
    change f (prod U (prod V T)) ≤ f (prod U (prod T V)) at hh
    rw [clock_backward,prod_sum,h.add] at hh
    have ht := TreeR.add_le_add_right (-(f (prod U (prod T V)))) hh
    rw [add_assoc,add_neg_cancel,add_zero] at ht
    exact TreeR.le_antisymm ht (h.pos V)

end LocalStar.Rootless.PaperG.Dynamics
