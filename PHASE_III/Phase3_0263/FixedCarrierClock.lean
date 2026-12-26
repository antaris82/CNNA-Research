import Phase3_0263.FixedEdgeOffRow
import Phase3_0263.FixedCarrierOperatorWeak
import Phase3_0220.CL218NativeCompoundFrame

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FixedCarrierClock
open EdgeReturn FixedEdgeOffRow FixedCarrierOperatorWeak StarCompression

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "U" => r163EdgeUnit
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "C" => r164EdgeCoord
local notation "Sub" => omegaHaarCompletion_difference

def proj (p : N) : H p → H p := p3cmEdgeMask p (fun e => decide (p = e.1))

def visible (p : N) (c : F) (x : H p) :=
  A p (Sub p x (proj p x)) (S p c (proj p x))

theorem proj_self (p : N) (x y : H p) : B p (proj p x) y = B p x (proj p y) :=
  p3cm_edge_mask_selfAdjoint p _ x y

theorem proj_idem (p : N) (x : H p) : proj p (proj p x) = proj p x :=
  p3cm_edge_mask_idem p _ x

theorem coord (p : N) (c : F) (x : H p) (e : J) :
    C p (visible p c x) e = if p = e.1 then c*C p x e else C p x e := by
  unfold visible r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left]
  change C p x e + -C p (proj p x) e + c*C p (proj p x) e = _
  unfold proj
  rw [p3cm_edge_mask_coord]
  by_cases h : p = e.1
  · rw [decide_eq_true h,ite_eq_left h,add_neg_cancel,zero_add]
    rfl
  · rw [decide_eq_false h,ite_eq_right h,neg_zero,add_zero,mul_zero,add_zero]
    rfl

theorem diff (p : N) (c : F) (x y : H p) :
    visible p c (Sub p x y) = Sub p (visible p c x) (visible p c y) := by
  apply r164EdgeCoord_ext p
  intro e
  have hh (x y : H p) : C p (Sub p x y) e = C p x e + -C p y e :=
    omegaHaarCompletion_pair_difference_left p x y (U p e)
  rw [coord,hh x y,hh (visible p c x) (visible p c y),coord,coord]
  by_cases h : p = e.1
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,left_distrib,mul_neg]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]

theorem cross_zero (p : N) (x : H p) : B p (Sub p x (proj p x)) (proj p x) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left,proj_self p x _,proj_idem,add_neg_cancel]

theorem energy (p : N) (c : F) (x : H p) :
    E p (visible p c x) = E p (Sub p x (proj p x)) + (c*c)*E p (proj p x) := by
  let z := Sub p x (proj p x)
  let v := proj p x
  have h : B p z v = 𝟘 := cross_zero p x
  have h' : B p v z = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans h
  change E p (A p z (S p c v)) = _
  rw [← omegaHaarCompletion_pair_self p (A p z (S p c v)),
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,h,h',mul_zero,add_zero,zero_add,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,← mul_assoc]

theorem energy_le (p : N) (c : F) (hc : c*c ≤ 𝟙) (x : H p) :
    E p (visible p c x) ≤ E p x := by
  have h := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (proj p x)) hc
  rw [mul_one,mul_comm (E p (proj p x))] at h
  have hh := TreeR.add_le_add_left (E p (Sub p x (proj p x))) h
  rw [add_comm (E p (Sub p x (proj p x))) (E p (proj p x)),
    p3_projection_energy_split p (proj p) (proj_self p) (proj_idem p) x,
    ← energy] at hh
  exact hh

theorem controlled_visible (p : N) (c : F) (hc : c*c ≤ 𝟙) :
    Controlled p (visible p c) := by
  refine ⟨?_,?_,?_,energy_le p c hc,?_⟩
  · apply r164EdgeCoord_ext p
    intro e
    rw [coord]
    change (if p = e.1 then c * B p (Z p) (U p e) else B p (Z p) (U p e)) = B p (Z p) (U p e)
    rw [omegaHaarCompletion_pair_zero_left,mul_zero]
    split <;> rfl
  · intro x y
    apply r164EdgeCoord_ext p
    intro e
    have hh (x y : H p) : C p (A p x y) e = C p x e + C p y e :=
      omegaHaarCompletion_pair_add_left p x y (U p e)
    rw [coord,hh x y,hh (visible p c x) (visible p c y),coord,coord]
    by_cases h : p = e.1
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,left_distrib]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  · intro a x
    apply r164EdgeCoord_ext p
    intro e
    have hh (x : H p) : C p (S p a x) e = a*C p x e :=
      omegaHaarCompletion_pair_scale_left p x (U p e) a
    rw [coord,hh,hh,coord]
    by_cases h : p = e.1
    · rw [ite_eq_left h,ite_eq_left h,mul_left_comm]
    · rw [ite_eq_right h,ite_eq_right h]
  · intro x y
    unfold r73HaarSqDist
    rw [← diff]
    exact energy_le p c hc _

theorem controlled_action (p : N) (q w r : TreeN → TreeN) (n : TreeN) :
    Controlled p (action p q w r n) := by
  let T := action p q w r n
  let W := turn p (q n) (w n)
  have he (x : H p) : E p (T x) = E p x := by
    rw [← omegaHaarCompletion_pair_self p (T x),isometry,omegaHaarCompletion_pair_self]
  refine ⟨?_,?_,?_,fun x => he x ▸ TreeR.le_refl _,?_⟩
  · apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_zero_pinned]
    apply (omegaHaarCompletion_energy_zero_iff p (T (Z p))).mp
    rw [he,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]
  · intro x y
    unfold action
    generalize r n = j
    induction j with
    | nil => rfl
    | cons h j ih =>
      cases h
      change W (W (UnaryPath.iterate (block p (q n) (w n)) j (A p x y))) = _
      dsimp only [W]
      rw [ih,NativeCompoundFrame.turn_add,NativeCompoundFrame.turn_add]
      rfl
  · intro a x
    unfold action
    generalize r n = j
    induction j with
    | nil => rfl
    | cons h j ih =>
      cases h
      change W (W (UnaryPath.iterate (block p (q n) (w n)) j (S p a x))) = _
      dsimp only [W]
      rw [ih,NativeCompoundFrame.turn_scale,NativeCompoundFrame.turn_scale]
      rfl
  · intro x y
    rw [SignMask.iso p T (isometry p q w r n) x y]
    exact TreeR.le_refl _

end LocalStar.Rootless.FixedCarrierClock
