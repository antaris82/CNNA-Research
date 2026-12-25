import Phase3_0231.CL229RootLayer
import Phase3_0220.CL218StarOverlap

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.EdgeReturn
open StarCompression StarResonance StarStride VisibleStride SComplex PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => r249Base
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)

def trace (k m : TreeN) : F := t * slope (ofQ (gain k m))

def mass (k : TreeN) : F := ofQ ((𝟙 + -inv (r249P k)) * (𝟙 + -inv (r249P k)))

def block (p : N) (k m : TreeN) (y : H p) := turn p k m (turn p k m y)

def root (p : N) (k : TreeN) (i : J k) := U p (p,i.idx)

variable (p : N) (k m : TreeN) (i : J k)

local notation "X" => root p k i
local notation "W" => turn p k m
local notation "T" => block p k m
local notation "r" => trace k m

def signal (y : H p) := B p X y

def mode (y : H p) := B p (P p (Q p k) X) y

def shift (y : H p) := signal p k i (W y) + -signal p k i y

def jump (y : H p) := signal p k i (T y) + -signal p k i y

local notation "a" => signal p k i
local notation "g" => mode p k i
local notation "d" => shift p k m i
local notation "j" => jump p k m i

theorem coordinate (y : H p) : a y = r164EdgeCoord p y (p,i.idx) :=
  omegaHaarCompletion_pair_comm p X y

theorem unit : a X = 𝟙 := r163EdgeUnit_pair_self p _

theorem initial_mode : g X = mass k := by
  unfold mode root mass
  rw [omegaHaarCompletion_pair_comm,r183RootProjectorEntry p p k i i,pt_self]

theorem mode_turn (y : H p) : g (W y) = B p (P p (Q p k) X) (childMirror p k m y) := by
  unfold mode
  rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]
  exact congrArg (B p X) (omegaHaarCompletion_reminimize_reflection p (Q p k) (childMirror p k m y))

theorem first_mode : g (W X) = -mass k := by
  rw [mode_turn,child_read,root,RootLayer.star_root p k m i.idx,
    omegaHaarCompletion_pair_zero_right,mul_zero,zero_add]
  exact congrArg (fun z : F => -z) (initial_mode p k i)

theorem mode_recurrence (hk : TreeN.PathLE k m) (y : H p) :
    g (W (W y)) = r * g (W y) + -g y := by
  have hc : visible p k (fun z => ofQ (pt i z)) = r249Eval p k [] i := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold visible
    rw [p3b_finite_linear_sum_pair,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i)]
  have he := StarStride.recurrence p k m hk (fun z => ofQ (pt i z)) y
  rw [hc] at he
  unfold mode root
  rw [StarOverlap.edge_projection,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,he,
    left_distrib,mul_neg,mul_left_comm (-ofQ (𝟙 + -inv (r249P k))),trace]

theorem step (y : H p) : d y = t * g (W y) := by
  rw [mode_turn]
  change B p X (omegaHaarCompletion_reflection p (Q p k) (childMirror p k m y)) + -B p X y = _
  rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
    child_read p k m X y,← star_pair,root,RootLayer.star_root p k m i.idx,
    omegaHaarCompletion_pair_zero_left,mul_zero,zero_add,neg_neg,add_assoc,add_neg_cancel,add_zero]

theorem shift_recurrence (hk : TreeN.PathLE k m) (y : H p) :
    d (W (W y)) = r * d (W y) + -d y := by
  rw [step,step,step,mode_recurrence p k m i hk (W y),
    left_distrib,mul_neg,mul_left_comm t]

theorem split (y : H p) : j y = d (W y) + d y := by
  unfold jump block shift
  rw [← add_assoc,LocalStar.sub_add_cancel']

theorem jump_recurrence (hk : TreeN.PathLE k m) (y : H p) :
    j (W (W y)) = r * j (W y) + -j y := by
  rw [split,split,split,shift_recurrence p k m i hk (W y),shift_recurrence p k m i hk y,
    left_distrib r (r * d (W y) + -d y) (d (W y)),neg_add,add_add_add_comm]

theorem even_recurrence (hk : TreeN.PathLE k m) (y : H p) :
    j (T (T y)) = (r*r + -t)*j (T y) + -j y := by
  unfold block
  have he := jump_recurrence p k m i hk y
  rw [jump_recurrence p k m i hk (W (W y)),jump_recurrence p k m i hk (W y),
    left_distrib,← mul_assoc,mul_neg]
  have h : r * j (W y) = j (W (W y)) + j y := by
    rw [he,LocalStar.sub_add_cancel']
  rw [h]
  let z := PE.var o
  let b := PE.var TreeN.one
  let c := PE.var TreeN.two
  have hp : polyCheck ((z*b + -(b+c)) + -b)
      ((z + -(PE.one+PE.one))*b + -c) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [r*r,j (W (W y)),j y]) hp

theorem first_two (hk : TreeN.PathLE k m) :
    j X = -(t*(t*(t*(ofQ (gain k m)*mass k)))) := by
  rw [split,step,step,mode_recurrence p k m i hk,first_mode,initial_mode]
  let z := PE.var o
  let b := PE.var TreeN.one
  let u := PE.one + PE.one
  have hp : polyCheck (u*((u*(u*z + -PE.one))*(-b) + -b) + u*(-b))
      (-(u*(u*(u*(z*b))))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (gain k m),mass k]) hp

theorem first_offset (hk : TreeN.PathLE k m) :
    j (W X) = r * j X := by
  rw [split,split,shift_recurrence p k m i hk,step,step,mode_recurrence p k m i hk,
    first_mode,initial_mode]
  let z := PE.var o
  let b := PE.var TreeN.one
  let u := PE.one + PE.one
  have hp : polyCheck ((z*(u*(z*(-b) + -b)) + -(u*(-b))) + u*(z*(-b) + -b))
      (z*(u*(z*(-b) + -b) + u*(-b))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [r,mass k]) hp

theorem calibration (hk : TreeN.PathLE k m) :
    a (T (T X)) + -𝟙 = (r*r) * (a (T X) + -𝟙) := by
  have hc : a (T (T X)) + -𝟙 = j (W (W X)) + j X := by
    unfold jump block
    rw [← add_assoc,LocalStar.sub_add_cancel',unit]
  rw [hc,jump_recurrence p k m i hk,first_offset p k m i hk,LocalStar.sub_add_cancel',
    ← mul_assoc]
  unfold jump block
  rw [unit]

theorem changes (hk : TreeN.PathLT k m) : j X ≠ 𝟘 := by
  have ht : t ≠ 𝟘 := by
    have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hh
    exact r171Positive_ne_zero _ (TreeR.lt_trans TreeR.zero_lt_one hh)
  have hg := r171Positive_ne_zero _ (show (𝟘 : F) < ofQ (gain k m) from
    (by rw [← ofQ_zero]; exact TreeR.ofQ_lt_ofQ (strict_gain k m hk).1))
  have hm : mass k ≠ 𝟘 := by
    unfold mass
    rw [ofQ_mul]
    have hn : ofQ (𝟙 + -inv (r249P k)) ≠ 𝟘 := by
      intro h
      rw [← ofQ_zero] at h
      exact omegaNoteArity_branching_den_ne_zero k (TreeR.ofQ_injective h)
    exact TreeR.mul_ne_zero' hn hn
  rw [first_two p k m i (TreeN.le_of_lt hk)]
  intro h
  have he := congrArg (fun z : F => -z) h
  rw [neg_neg,neg_zero] at he
  exact TreeR.mul_ne_zero' ht
    (TreeR.mul_ne_zero' ht (TreeR.mul_ne_zero' ht (TreeR.mul_ne_zero' hg hm))) he

theorem resonance (hk : TreeN.PathLT k m) :
    j (W X) = -j X ↔
      (k = o ∧ m = TreeN.one) ∨ (k = TreeN.one ∧ m = StarSampling.seven) := by
  rw [← StarSampling.arity_iff,first_offset p k m i (TreeN.le_of_lt hk)]
  constructor
  · intro h
    have hc : r = -𝟙 := by
      apply TreeR.mul_left_cancel_of_ne (changes p k m i hk)
      rw [mul_comm _ r,h,mul_neg,mul_one]
    have hr : r = ofQ (StarSampling.four (gain k m)) + -t := by
      unfold trace slope StarSampling.four
      rw [left_distrib,mul_neg,mul_one,omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add,
        ofQ_add,ofQ_add]
    have ho : (𝟙 : F) + -t = -𝟙 := by
      unfold omegaRealTwo
      rw [neg_add,← add_assoc,add_neg_cancel,zero_add]
    rw [hr] at hc
    apply TreeR.ofQ_injective
    rw [ofQ_one]
    exact CRing.add_right_cancel (hc.trans ho.symm)
  · intro h
    change t * slope (ofQ (gain k m)) * j X = _
    rw [StarResonance.quarter k m h,neg_mul,one_mul]

def sample (n : TreeN) := a (UnaryPath.iterate T n X)

local notation "u" => sample p k m i

theorem chord : r73HaarSqDist p (T X) X = t * (𝟙 + -u TreeN.one) := by
  have he : B p (T X) (T X) = B p X X := by
    unfold block
    rw [StarPeriod.turn_pair,StarPeriod.turn_pair]
  rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    he,omegaHaarCompletion_pair_comm p (T X) X]
  change (a X + -a (T X)) + -(a (T X) + -a X) = t * (𝟙 + -a (T X))
  rw [unit,neg_add,neg_neg,add_comm (-a (T X)) 𝟙,omegaRealTwo_mul_eq_add]

theorem sample_recurrence (hk : TreeN.PathLE k m) (n : TreeN) :
    u (s (s (s n))) + -u (s (s n)) =
      (r*r + -t)*(u (s (s n)) + -u (s n)) + -(u (s n) + -u n) :=
  even_recurrence p k m i hk (UnaryPath.iterate T n X)

theorem sample_calibration (hk : TreeN.PathLT k m) (c : F) :
    u TreeN.two + -𝟙 = c * (u TreeN.one + -𝟙) ↔ c = r*r := by
  have hn := changes p k m i hk
  unfold jump at hn
  rw [unit] at hn
  change a (T (T X)) + -𝟙 = c * (a (T X) + -𝟙) ↔ _
  rw [calibration p k m i (TreeN.le_of_lt hk)]
  constructor
  · intro h
    apply TreeR.mul_left_cancel_of_ne hn
    rw [mul_comm _ c,mul_comm _ (r*r),h]
  · intro h
    rw [h]

theorem prediction (hk : TreeN.PathLT k m) (q : N) (b l : TreeN) (z : J b)
    (hb : TreeN.PathLE b l)
    (h₁ : u TreeN.one = sample q b l z TreeN.one)
    (h₂ : u TreeN.two = sample q b l z TreeN.two) (n : TreeN) :
    u n = sample q b l z n := by
  let v := sample q b l z
  have hc : trace b l * trace b l = r*r := by
    apply (sample_calibration p k m i hk _).mp
    rw [h₁,h₂]
    exact calibration q b l z hb
  have ha (j₀ : TreeN) : u j₀ = v j₀ ∧ u (s j₀) = v (s j₀) ∧ u (s (s j₀)) = v (s (s j₀)) := by
    induction j₀ with
    | nil => exact ⟨(unit p k i).trans (unit q b z).symm,h₁,h₂⟩
    | cons h n₀ ih =>
      cases h
      refine ⟨ih.2.1,ih.2.2,?_⟩
      have hh := sample_recurrence p k m i (TreeN.le_of_lt hk) n₀
      have hv := sample_recurrence q b l z hb n₀
      rw [ih.1,ih.2.1,ih.2.2] at hh
      rw [hc] at hv
      exact CRing.add_right_cancel (hh.trans hv.symm)
  exact (ha n).1

end LocalStar.Rootless.EdgeReturn
