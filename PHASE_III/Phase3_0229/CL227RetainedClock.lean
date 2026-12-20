import Phase3_0225.CL223JoinedMean
import Phase3_0227.CL225StarBound
import Phase3_0229.CL227EdgeLift

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RetainedClock
open JoinedStar JoinedMean SharedTicks MeanResponse StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "I" => Child (r248Arity o)
local notation "t" => omegaRealTwo

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "L" => omegaHaarCompletion_scale p
local notation "K" => keep p i

def mirror (Q : H → H) (x : H) := D (L t (Q x)) x

def next (W Q : H → H) (x y : H) := K (D (L t (W (Q y))) (mirror p Q x))

private theorem diff_map (W : H → H) (h : ∀ x y, B (W x) (W y) = B x y) (x y : H) :
    W (D x y) = D (W x) (W y) := by
  have he (z : H) : B (W z) (D (W (D x y)) (D (W x) (W y))) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      h,h,h,omegaHaarCompletion_pair_difference_right,add_neg_cancel]
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply (omegaHaarCompletion_pair_definite p _).mp
  rw [omegaHaarCompletion_pair_difference_left,he,omegaHaarCompletion_pair_difference_left,
    he,he,neg_zero,add_zero,neg_zero,add_zero]

private theorem mean_read (u x y : H) :
    B u (mean p x y) = ofQ omegaHalfQ * (B u x + B u y) := by
  unfold mean weighted
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,left_distrib]

private theorem keep_self (u x : H) : B u (K x) = B (K u) x := (actual p i).self u x

private theorem close (T S W Q : H → H)
    (ht : ∀ x y, B x (T y) = B (T x) y)
    (hf : ∀ x, T (K x) = K x)
    (hm : ∀ x, K x = mean p (T x) (S x))
    (hw : ∀ x y, B (W x) (W y) = B x y)
    (hc : ∀ x, W (T x) = T (W x))
    (hq : ∀ x y, B (Q x) y = B x (Q y))
    (hs : ∀ x, Q (S x) = Q x)
    (hr : ∀ x, W (mirror p Q (W x)) = mirror p Q x)
    (x : H) : K (W (W x)) = next p i W Q (K x) (K (W x)) := by
  let f := fun y => mean p (T y) y
  have hk (y : H) : K (f y) = K y := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold f
    rw [keep_self, keep_self, mean_read, ht, hf, left_distrib, ← right_distrib, half_sum, one_mul]
  have hu (y : H) : Q (f y) = Q (K y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold f
    rw [hm, ← hq, ← hq, mean_read, mean_read, hq z y, hq z (S y), hs]
  have hwf (y : H) : W (f y) = f (W y) := by
    unfold f mean weighted
    rw [EdgeLift.maps_add p W hw, EdgeLift.maps_scale p W hw,
      EdgeLift.maps_scale p W hw, hc]
  have hh := hr (f x)
  unfold mirror at hh
  rw [diff_map p W hw,EdgeLift.maps_scale p W hw, hwf, hwf,hu,hu] at hh
  apply omegaHaarCompletion_pair_ext p
  intro z
  have he := congrArg (B (K z)) hh
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    ← keep_self p i z (f _), ← keep_self p i z (f _), hk, hk] at he
  unfold next mirror
  rw [keep_self p i z (D _ _),omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    ← keep_self p i z (K x),stops,← he,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem first_read (x : H) : K (first p x) = K x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [keep_self,first_self,(output_stable p i z).1,keep_self]

theorem second_read (x : H) : K (second p i x) = K x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [keep_self,second_self,(output_stable p i z).2,keep_self]

theorem upper (x : H) : K (W0 p (W0 p x)) = next p i (W0 p) (E0 p) (K x) (K (W0 p x)) := by
  apply close p i (first p) (second p i) (W0 p) (E0 p) (first_self p)
    (fun z => (output_stable p i z).1) (fun _ => rfl)
    (StarPeriod.turn_pair p o TreeN.one) (fun _ => rfl)
    (star_pair p o TreeN.one) (shared_static p i)
  intro z
  let a := r249Base p o
  let c := childMirror p o TreeN.one
  change omegaHaarCompletion_reflection p a
    (c (c (omegaHaarCompletion_reflection p a (c z)))) = c z
  unfold c
  rw [StarBound.mirror_twice,omegaHaarCompletion_reflection_involution]

def outside (x : H) := D x (E0 p x)

private theorem outside_self (x y : H) : B (outside p x) y = B x (outside p y) := by
  unfold outside E0
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,star_pair]

private theorem transfer (a b c d : TreeR QStar) (h : a + -b = c + -d) :
    c + -a = d + -b := by
  apply add_right_cancel (c := -d)
  rw [add_assoc,add_comm (-a),← add_assoc,← h,add_comm a,add_assoc,add_neg_cancel,add_zero,
    add_comm d,add_assoc,add_neg_cancel,add_zero]

private theorem outside_static (x : H) : outside p (first p x) = outside p x := by
  have he : E0 p (D (first p x) x) = D (first p x) x :=
    (StarSupport.support p o TreeN.one (TreeN.zero_lt_succ _) StarSampling.binary_triple
      (first_static p) x).2
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hu := congrArg (B z) he
  unfold E0 at hu
  rw [← star_pair,omegaHaarCompletion_pair_difference_right,
    star_pair,star_pair,omegaHaarCompletion_pair_difference_right] at hu
  unfold outside E0
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact transfer _ _ _ _ hu

private theorem lower_pair (x y : H) : B (W1 p i x) (W1 p i y) = B x y := by
  unfold W1
  rw [r252_rebase_pair,StarPeriod.turn_pair,r252_rebase_pair]

private theorem lower_reverse (x : H) :
    W1 p i (omegaHaarCompletion_reflection p (r249Base (v p i) TreeN.one) (W1 p i x)) =
      omegaHaarCompletion_reflection p (r249Base (v p i) TreeN.one) x := by
  unfold W1
  rw [omegaHaarCompletion_reflection_rebase, omegaHaarCompletion_rebase_comp,
    omegaHaarCompletion_rebase_id]
  let r := omegaHaarCompletion_reflection (v p i) (r249Base (v p i) TreeN.one)
  let c := childMirror (v p i) TreeN.one StarSampling.seven
  change omegaHaarCompletion_rebase (v p i) p
    (r (c (r (r (c (omegaHaarCompletion_rebase p (v p i) x)))))) = _
  unfold r c
  rw [omegaHaarCompletion_reflection_involution,StarBound.mirror_twice,
    omegaHaarCompletion_reflection_rebase, omegaHaarCompletion_rebase_comp,
    omegaHaarCompletion_rebase_id]

private theorem shared_change (x : H) :
    E0 p (D (W1 p i x) x) = D1 p i (D (W1 p i x) x) := by
  let d := D (W1 p i x) x
  have hall : (fun j : I => D1 p j d) = (fun j : I => D1 p j (D1 p i d)) := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (omegaHaarCompletion_reminimize_idem p _ _).symm
    · rw [sibling_d1 p i j hj]
      change omegaHaarCompletion_reminimize p _ (D (W1 p i x) x) = Z
      rw [omegaHaarCompletion_reminimize_difference]
      exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr (sibling_turn p i j hj x)
  have he : E0 p d = E0 p (D1 p i d) := by
    change p3bFiniteLinearSum p _ (fun j : I => D1 p j d) (fun _ => 𝟙) =
      p3bFiniteLinearSum p _ (fun j : I => D1 p j (D1 p i d)) (fun _ => 𝟙)
    rw [hall]
  exact he.trans (shared_fixed p i _ (omegaHaarCompletion_reminimize_idem p _ _))

local notation "C" => childMirror p o TreeN.one
local notation "R" => omegaHaarCompletion_reflection p (r249Base (v p i) TreeN.one)
local notation "W" => W1 p i

private theorem delta_static (x : H) : D (C (W x)) (R (W x)) = D (C x) (R x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hh : B z (R (W x)) + -B z (R x) = B z (C (W x)) + -B z (C x) := by
    have hc (u : H) : B z (C u) = B (C z) u := (child_self _ _ _ _ _).symm
    rw [← omegaHaarCompletion_reflection_selfAdjoint,← omegaHaarCompletion_reflection_selfAdjoint,
      hc,hc,← omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_reflection_selfAdjoint,child_self,child_read,omegaHaarCompletion_pair_reflection_right]
    change t * B z (D1 p i (D (W x) x)) + -B z (D (W x) x) =
        t * B z (E0 p (D (W x) x)) + -B z (D (W x) x)
    rw [shared_change]
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact transfer _ _ _ _ hh

private theorem delta_fixed (x : H) : W (D (C x) (R x)) = D (C x) (R x) := by
  let d := fun y => D (C y) (R y)
  have he (u z : H) : B (d u) z = B u (d z) := by
    unfold d
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      child_self,omegaHaarCompletion_reflection_selfAdjoint]
  have hw (z : H) : B (W z) (d x) = B z (d x) := by
    rw [← he, ← he z,show d (W z) = d z from delta_static p i z]
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply (omegaHaarCompletion_pair_definite p _).mp
  change B (D (W (d x)) (d x)) (D (W (d x)) (d x)) = 𝟘
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right p (d x) (W (d x)) (d x),lower_pair,omegaHaarCompletion_pair_comm p (d x) (W (d x)),
    hw,add_neg_cancel]

theorem shared_reverse (x : H) : W (C (W x)) = C x := by
  have hh : D (W (C (W x))) (R x) = D (C x) (R x) := by
    rw [← lower_reverse p i x,← diff_map p W (lower_pair p i)]
    rw [delta_static,delta_fixed,lower_reverse]
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hu := congrArg (B z) hh
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right] at hu
  exact add_right_cancel hu

private theorem outside_mirror (x : H) : mirror p (outside p) x = G (C x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold mirror outside E0
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,child_read,
    left_distrib,mul_neg,omegaRealTwo_mul_eq_add,neg_add,neg_neg,
    add_comm (B z x + B z x),add_assoc,add_assoc,add_neg_cancel,add_zero]

theorem lower (x : H) : K (W (W x)) = next p i W (outside p) (K x) (K (W x)) := by
  apply close p i (second p i) (first p) W (outside p) (second_self p i)
    (fun z => (output_stable p i z).2) _ (lower_pair p i) (fun _ => rfl)
    (outside_self p) (outside_static p)
  · intro z
    rw [outside_mirror,outside_mirror]
    have hn (u : H) : W (G u) = G (W u) := by
      rw [← r177Scale_negOne,EdgeLift.maps_scale p W (lower_pair p i),r177Scale_negOne]
    rw [hn,shared_reverse]
  · intro z
    unfold keep MeanProjection.M mean weighted
    rw [omegaHaarCompletion_add_comm]

def reads (f : H → H) (x : H) : H × H := (K x, K (f x))

def update (f Q : H → H) (a : H × H) : H × H := (a.2,next p i f Q a.1 a.2)

theorem upper_update (x : H) :
    reads p i (W0 p) (W0 p x) = update p i (W0 p) (E0 p) (reads p i (W0 p) x) :=
  congrArg (fun z => (K (W0 p x),z)) (upper p i x)

theorem lower_update (x : H) :
    reads p i W (W x) = update p i W (outside p) (reads p i W x) :=
  congrArg (fun z => (K (W x),z)) (lower p i x)

theorem track (f Q : H → H)
    (h : ∀ x, reads p i f (f x) = update p i f Q (reads p i f x))
    (x : H) (n : TreeN) :
    reads p i f (SharedTicks.run f x n) =
      SharedTicks.run (update p i f Q) (reads p i f x) n := by
  induction n with
  | nil => rfl
  | cons _ n ih => rw [SharedTicks.run,SharedTicks.run,h,ih]

theorem tracks (x : H) (n : TreeN) :
    reads p i (W0 p) (SharedTicks.run (W0 p) x n) =
      SharedTicks.run (update p i (W0 p) (E0 p)) (reads p i (W0 p) x) n ∧
    reads p i W (SharedTicks.run W x n) =
      SharedTicks.run (update p i W (outside p)) (reads p i W x) n :=
  ⟨track p i _ _ (upper_update p i) x n,track p i _ _ (lower_update p i) x n⟩

end LocalStar.Rootless.RetainedClock
