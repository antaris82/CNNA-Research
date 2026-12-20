import Phase3_0116.PrimitiveWordGroup
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.MovingReadBudget
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "d" => r86C_haarDist
local notation "n" => r85D_energyNorm

def motion (p : N) (w : List OmegaHaarAnchorIndex) (x : H p) : H p :=
  r181ResponseEval p (p3dkPrimitiveWordExpr w) x

private theorem motion_pair (p : N) (w : List OmegaHaarAnchorIndex) (x v : H p) :
    B p (motion p w x) (motion p w v) = B p x v :=
  p3dk_primitive_word_pair p w x v

theorem read_defect (p : N) (w : List OmegaHaarAnchorIndex) (x v y u : H p) :
    B p y u + -(B p x v) =
      B p (D p y (motion p w x)) u + B p (motion p w x) (D p u (motion p w v)) := by
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    motion_pair p w x v, add_assoc,
    ← add_assoc (-(B p (motion p w x) u)), neg_add_cancel, zero_add]

theorem read_upper (p : N) (w : List OmegaHaarAnchorIndex) (x v y u : H p) :
    B p y u + -(B p x v) ≤
      d p y (motion p w x) * n p u + n p x * d p u (motion p w v) := by
  rw [read_defect p w x v y u]
  have h : n p (motion p w x) = n p x := by
    unfold r85D_energyNorm
    rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
      motion_pair p w x x]
  have hu := TreeR.add_le_add (r85D_pair_le_norm_mul p (D p y (motion p w x)) u)
    (r85D_pair_le_norm_mul p (motion p w x) (D p u (motion p w v)))
  rw [h] at hu
  exact hu

theorem read_reverse_upper (p : N) (w : List OmegaHaarAnchorIndex) (x v y u : H p) :
    B p x v + -(B p y u) ≤
      d p y (motion p w x) * n p u + n p x * d p u (motion p w v) := by
  have he : B p x v + -(B p y u) =
      B p (D p (motion p w x) y) u + B p (motion p w x) (D p (motion p w v) u) := by
    rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
      motion_pair p w x v]
    generalize B p (motion p w x) u = a
    generalize B p y u = b
    generalize B p x v = c
    rw [add_comm a (-b), add_comm c (-a), add_assoc (-b) a ((-a) + c),
      ← add_assoc a (-a) c, add_neg_cancel a, zero_add, add_comm (-b) c]
  rw [he]
  have h : n p (motion p w x) = n p x := by
    unfold r85D_energyNorm
    rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
      motion_pair p w x x]
  have hu := TreeR.add_le_add (r85D_pair_le_norm_mul p (D p (motion p w x) y) u)
    (r85D_pair_le_norm_mul p (motion p w x) (D p (motion p w v) u))
  rw [h] at hu
  change _ ≤ d p (motion p w x) y * n p u + n p x * d p (motion p w v) u at hu
  rw [r87C_haarDist_comm p (motion p w x) y, r87C_haarDist_comm p (motion p w v) u] at hu
  exact hu

theorem exact_state_defect (p : N) (w : List OmegaHaarAnchorIndex) (x v u : H p) :
    B p (motion p w x) u + -(B p x v) =
      B p (motion p w x) (D p u (motion p w v)) := by
  rw [omegaHaarCompletion_pair_difference_right, motion_pair p w x v]

theorem exact_state_probe_witness (p : N) (w : List OmegaHaarAnchorIndex) (v u : H p) :
    let a := D p u (motion p w v)
    let x := motion p (p3dnReverseWord w) a
    B p (motion p w x) u + -(B p x v) = E p a := by
  intro a x
  rw [exact_state_defect]
  change B p (motion p w x) a = E p a
  have h : motion p w x = a := p3dn_reverse_right_inverse p w a
  rw [h, omegaHaarCompletion_pair_self]

theorem all_exact_reads_iff (p : N) (w : List OmegaHaarAnchorIndex) (v u : H p) :
    (∀ x, B p (motion p w x) u = B p x v) ↔ u = motion p w v := by
  constructor
  · intro h
    let a := D p u (motion p w v)
    let x := motion p (p3dnReverseWord w) a
    have hw : B p (motion p w x) u + -(B p x v) = E p a := exact_state_probe_witness p w v u
    rw [h x, add_neg_cancel] at hw
    have hz : a = omegaHaarCompletion_zero p := by
      apply (omegaHaarCompletion_pair_definite p a).mp
      rw [omegaHaarCompletion_pair_self]
      exact hw.symm
    exact (omegaHaarCompletion_difference_zero_iff p _ _).1 hz
  · intro h x
    rw [h]
    exact p3dk_primitive_word_pair p w x v

end LocalStar.Rootless.MovingReadBudget
