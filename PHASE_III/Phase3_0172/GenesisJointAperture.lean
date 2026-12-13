import Phase3_0171.GenesisLocalInlet
import Phase3_0171.GenesisJointGateLaws

open CSR CRing TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => (fun (t : TreeZ) (b : TreeN) =>
  OmegaHaarAnchorIndex.mk (OmegaNode.spine t) b)
local notation "F" => p3selTransport (-TreeZ.oneZ)
local notation "I" => cnnaMemory_iter
local notation "j" => TreeZ.oneZ
local notation "X" => ffJointDefect
local notation "W" => ffJointDelayedStep
local notation "T" => (fun (p : N) (v : H p) => F p (F p v))

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem ff_ap_nested (z : TreeZ) (b : TreeN) :
    OmegaHaarAnchorLE (A (z+j) b) (A z b) :=
  p3gp_anchor_le (OmegaNode.spine z) b TreeN.zero (TreeN.zero_lt_succ _)

private theorem ff_ap_parent_fixed (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : P p (A (z+j) b) x = x) : P p (A z b) x = x := by
  have hh := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_ap_nested z b) x
  rw [hx] at hh
  exact hh

private theorem ff_ap_defect_fixed (p : N) (z : TreeZ) (b n : TreeN) :
    P p (A z b) (X p z b false n) = X p z b false n := by
  have he : X p z b false n = p3jdDefectVector p z b n := p3jd_defect_fixes p z b n
  rw [he,p3jd_parent_fixes]

theorem ff_joint_gate_parent_keeps (p : N) (z : TreeZ) (b n : TreeN) (x : H p)
    (hx : P p (A z b) x = x) : P p (A z b) (ffJointGate p z b n x) = ffJointGate p z b n x := by
  unfold ffJointGate ffJointSwap p3jrDyad
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_difference,hx,ff_ap_defect_fixed,ff_joint_local_nuisance_in_region]

def ffJointFront (z : TreeZ) : TreeN → TreeZ
  | .zero => z
  | .succ k => (ffJointFront z k+j)+j

theorem ff_joint_front_le (z : TreeZ) (b k d : TreeN) :
    OmegaHaarAnchorLE (A (ffJointFront z (k+d)) b) (A (ffJointFront z k) b) := by
  induction d with
  | nil =>
    change OmegaHaarAnchorLE (A (ffJointFront z (k+TreeN.zero)) b) _
    rw [TreeN.add_zero]
    exact ⟨TreeN.le_refl _,.origin⟩
  | cons c d ih =>
    cases c
    change OmegaHaarAnchorLE (A (ffJointFront z (k+TreeN.succ d)) b) _
    rw [TreeN.add_succ]
    change OmegaHaarAnchorLE (A ((ffJointFront z (k+d)+j)+j) b) _
    exact omegaHaarAnchorLE_trans _ _ _
      (omegaHaarAnchorLE_trans _ _ _ (ff_ap_nested _ b) (ff_ap_nested _ b)) ih

theorem ff_joint_transport_front (p : N) (z : TreeZ) (b k : TreeN) (x : H p)
    (hx : P p (A z b) x = x) :
    P p (A (ffJointFront z k) b) (I p (T p) k x) = I p (T p) k x := by
  induction k with
  | nil => exact hx
  | cons c k ih =>
    cases c
    let y := I p (T p) k x
    change P p (A ((ffJointFront z k+j)+j) b) (F p (F p y)) = F p (F p y)
    rw [← p3ar_projection_shift,← p3ar_projection_shift,ih]

private theorem ff_ap_iter_add (p : N) (U : H p → H p) (k d : TreeN) (x : H p) :
    I p U (k+d) x = I p U k (I p U d x) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change U (I p U (k+d) x) = U (I p U k (I p U d x))
    rw [ih]

theorem ff_joint_gate_only_first_local (p : N) (z : TreeZ) (b n m k : TreeN) (x : H p)
    (hx : P p (A z b) x = x) :
    I p (W p z b n m) (TreeN.succ k) x =
      I p (T p) (TreeN.succ k) (ffJointGate p z b m (ffJointGate p z b n x)) := by
  let y := ffJointGate p z b m (ffJointGate p z b n x)
  have hy : P p (A z b) y = y :=
    ff_joint_gate_parent_keeps p z b m _ (ff_joint_gate_parent_keeps p z b n x hx)
  have hy' : P p (A ((z+j)+j) b) (T p y) = T p y :=
    ff_joint_transport_front p z b TreeN.one y hy
  rw [← TreeN.add_zero k,← TreeN.add_succ]
  rw [ff_ap_iter_add,ff_ap_iter_add]
  exact (ff_joint_deep_iter_transport p z b n m k (T p y) hy').1

theorem ff_joint_all_local_front (p : N) (z : TreeZ) (b n m k : TreeN) (x : H p)
    (hx : P p (A z b) x = x) :
    P p (A (ffJointFront z k) b) (I p (W p z b n m) k x) = I p (W p z b n m) k x := by
  cases k with
  | nil => exact hx
  | cons c k =>
    cases c
    change P p (A (ffJointFront z (TreeN.succ k)) b) (I p (W p z b n m) (TreeN.succ k) x) =
      I p (W p z b n m) (TreeN.succ k) x
    rw [ff_joint_gate_only_first_local p z b n m k x hx]
    exact ff_joint_transport_front p z b (TreeN.succ k) _
      (ff_joint_gate_parent_keeps p z b m _ (ff_joint_gate_parent_keeps p z b n x hx))

theorem ff_joint_finite_aperture_dark (p : N) (z : TreeZ) (b n m k d : TreeN) (x : H p)
    (hx : P p (A z b) x = x) :
    let y := I p (W p z b n m) (k+d) x
    D p (P p (A z b) y) (P p (A (ffJointFront z k) b) y) = Z p := by
  let y := I p (W p z b n m) (k+d) x
  have hy := ff_joint_all_local_front p z b n m (k+d) x hx
  change D p (P p (A z b) y) (P p (A (ffJointFront z k) b) y) = Z p
  have hk := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_joint_front_le z b k d) y
  rw [hy] at hk
  have hz := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_joint_front_le z b TreeN.zero (k+d)) y
  rw [TreeN.zero_add,hy] at hz
  change P p (A z b) y = y at hz
  change P p (A (ffJointFront z k) b) y = y at hk
  rw [hk,hz]
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_difference_right,add_neg_cancel,omegaHaarCompletion_pair_zero_right]

private theorem ff_ap_word_pair (p : N) (z : TreeZ) (b n m k : TreeN) (x y : H p) :
    B p (I p (W p z b n m) k x) (I p (W p z b n m) k y) = B p x y := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    let x' := I p (W p z b n m) k x
    let y' := I p (W p z b n m) k y
    change B p (W p z b n m x') (W p z b n m y') = _
    unfold ffJointDelayedStep
    rw [p3sel_transport_pair,p3sel_transport_pair,ff_joint_gate_pair,ff_joint_gate_pair,ih]

theorem ff_joint_label_pullback_all (p : N) (z : TreeZ) (b n m k : TreeN)
    (hn : m ≠ n) (x : H p) :
    B p (I p (T p) (TreeN.succ k) (X p z b true n))
      (I p (W p z b n m) (TreeN.succ k) x) = B p (X p z b false n) x := by
  have hh := ff_joint_gate_only_first_local p z b n m k (X p z b false n)
    (ff_ap_defect_fixed p z b n)
  rw [ff_joint_gate_select,ff_joint_gate_pass p z b m n hn true] at hh
  rw [← hh,ff_ap_word_pair]

private def ap0 : PE := PE.var TreeN.zero
private def ap1 : PE := PE.var TreeN.one

private theorem ffApertureSquareCert : polyCheck
    ((ap0 + -(ap1*ap1)) + -(ap1*(ap1 + -ap1))) (ap0 + -(ap1*ap1)) = true := by
  decide +kernel

theorem ff_joint_perfect_label_only_ray (p : N) (z : TreeZ) (b n m k : TreeN)
    (hn : m ≠ n) (x : H p) (hx : B p x x = 𝟙)
    (hfull :
      let a := B p (I p (T p) (TreeN.succ k) (X p z b true n))
        (I p (W p z b n m) (TreeN.succ k) x)
      a*a = 𝟙) :
    x = S p (B p (X p z b false n) x) (X p z b false n) := by
  dsimp only at hfull
  rw [ff_joint_label_pullback_all p z b n m k hn] at hfull
  let u := X p z b false n
  let c := B p u x
  have hu : B p u u = 𝟙 := by
    unfold u
    rw [ff_joint_defect_gram,ite_eq_left (rfl : false = false),ite_eq_left (rfl : n = n)]
  let v := D p x (S p c u)
  have he : B p v v = B p x x + -(c*c) := by
    unfold v
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm p x u,hu,mul_one]
    exact polyCheck_sound (ρ := lookup [B p x x,c]) ffApertureSquareCert
  change c*c = 𝟙 at hfull
  rw [hx,hfull,add_neg_cancel] at he
  have hz := (omegaHaarCompletion_pair_definite p v).mp he
  apply omegaHaarCompletion_pair_ext p
  intro t
  have hh := congrArg (B p t) hz
  change B p t (D p x (S p c u)) = B p t (Z p) at hh
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right] at hh
  have h := congrArg (fun q => q + B p t (S p c u)) hh
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_gate_parent_keeps
#print axioms LocalStar.Rootless.ff_joint_front_le
#print axioms LocalStar.Rootless.ff_joint_transport_front
#print axioms LocalStar.Rootless.ff_joint_gate_only_first_local
#print axioms LocalStar.Rootless.ff_joint_all_local_front
#print axioms LocalStar.Rootless.ff_joint_finite_aperture_dark
#print axioms LocalStar.Rootless.ff_joint_label_pullback_all
#print axioms LocalStar.Rootless.ff_joint_perfect_label_only_ray
