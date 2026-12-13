import Phase3_0001.Reduction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_energy p
local notation "A" => omegaHaarCompletion_add p

variable (a : OmegaHaarAnchorIndex)
local notation "P" => omegaHaarCompletion_reminimize p a
local notation "Q" => omegaHaarCompletion_residual p a

theorem cnnaMemory_sector_return (b d : OmegaHaarAnchorIndex) (m n : TreeN) (X : H) :
    omegaHaarCompletion_difference p (p3Observed p P b d (m+n) X)
      (p3Observed p P b d m (p3Observed p P b d n X)) =
    P (omegaHaarCompletion_responseIterate p b d m
      (Q (omegaHaarCompletion_responseIterate p b d n (P X)))) :=
  p3_observation_memory p P (omegaHaarCompletion_reminimize_selfAdjoint p a)
    (omegaHaarCompletion_reminimize_idem p a) b d m n X

def cnnaMemory_iter (D : H → H) : TreeN → H → H
  | .zero, X => X
  | .succ n, X => D (cnnaMemory_iter D n X)

def cnnaMemory_forcing (D : H → H) (f : TreeN → H) : TreeN → H
  | .zero => omegaHaarCompletion_zero p
  | .succ n => A (f n) (D (cnnaMemory_forcing D f n))

theorem cnnaMemory_residual_add (X Y : H) : Q (A X Y) = A (Q X) (Q Y) := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  change omegaHaarCompletion_pair p Z (omegaHaarCompletion_difference p (A X Y) (P (A X Y))) =
    omegaHaarCompletion_pair p Z (A (omegaHaarCompletion_difference p X (P X))
      (omegaHaarCompletion_difference p Y (P Y)))
  rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    neg_add, add_assoc, add_assoc, add_left_comm (omegaHaarCompletion_pair p Z Y)]

theorem cnnaMemory_exact_eliminate (T : H → H) (hT : ∀ X Y, T (A X Y) = A (T X) (T Y))
    (X : H) (n : TreeN) :
    Q (cnnaMemory_iter p T n X) =
    A (cnnaMemory_iter p (fun Y => Q (T Y)) n (Q X))
      (cnnaMemory_forcing p (fun Y => Q (T Y)) (fun k => Q (T (P (cnnaMemory_iter p T k X)))) n) := by
  induction n with
  | nil =>
    change Q X = A (Q X) (omegaHaarCompletion_zero p)
    exact (omegaHaarCompletion_add_zero p _).symm
  | cons u n ih =>
    let Z := cnnaMemory_iter p T n X
    change Q (T Z) =
      A (Q (T (cnnaMemory_iter p (fun Y => Q (T Y)) n (Q X))))
        (A (Q (T (P Z))) (Q (T (cnnaMemory_forcing p (fun Y => Q (T Y))
          (fun k => Q (T (P (cnnaMemory_iter p T k X)))) n))))
    calc
      Q (T Z) = A (Q (T (P Z))) (Q (T (Q Z))) := by
        conv => lhs; rw [← omegaHaarCompletion_residual_decompose p a Z, hT, cnnaMemory_residual_add]
      _ = _ := by
        rw [show Q Z = _ from ih, hT, cnnaMemory_residual_add, ← omegaHaarCompletion_add_assoc,
          omegaHaarCompletion_add_comm p (Q (T (P Z))), omegaHaarCompletion_add_assoc]

def cnnaMemory_returnEnergy (T : H → H) (Y : H) : TreeN → TreeR QStar
  | .zero => 𝟘
  | .succ n => cnnaMemory_returnEnergy T Y n +
      E (P (T (cnnaMemory_iter p (fun Z => Q (T Z)) n Y)))

theorem cnnaMemory_return_budget (T : H → H) (hT : ∀ Y, E (T Y) = E Y) (Y : H) (n : TreeN) :
    cnnaMemory_returnEnergy p a T Y n + E (cnnaMemory_iter p (fun Z => Q (T Z)) n Y) = E Y := by
  induction n with
  | nil => exact zero_add _
  | cons u n ih =>
    change (cnnaMemory_returnEnergy p a T Y n + E (P (T (cnnaMemory_iter p (fun Z => Q (T Z)) n Y)))) +
      E (Q (T (cnnaMemory_iter p (fun Z => Q (T Z)) n Y))) = E Y
    rw [add_assoc, ← omegaHaarCompletion_reminimize_pythagoras, hT]
    exact ih
def cnnaMemory_hiddenRun (T : TreeN → H → H) (Y : H) : TreeN → H
  | .zero => Y
  | .succ n => Q (T n (cnnaMemory_hiddenRun T Y n))

def cnnaMemory_hiddenReadEnergy (T : TreeN → H → H) (Y : H) : TreeN → TreeR QStar
  | .zero => 𝟘
  | .succ n => cnnaMemory_hiddenReadEnergy T Y n + E (P (T n (cnnaMemory_hiddenRun p a T Y n)))

theorem cnnaMemory_variable_return_budget (T : TreeN → H → H) (hT : ∀ n Y, E (T n Y) = E Y)
    (Y : H) (n : TreeN) :
    cnnaMemory_hiddenReadEnergy p a T Y n + E (cnnaMemory_hiddenRun p a T Y n) = E Y := by
  induction n with
  | nil => exact zero_add _
  | cons u n ih =>
    change (cnnaMemory_hiddenReadEnergy p a T Y n + E (P (T n (cnnaMemory_hiddenRun p a T Y n)))) +
      E (Q (T n (cnnaMemory_hiddenRun p a T Y n))) = E Y
    rw [add_assoc, ← omegaHaarCompletion_reminimize_pythagoras, hT]
    exact ih

theorem cnnaMemory_reflection_return_budget (cuts : TreeN → OmegaHaarAnchorIndex) (Y : H) (n : TreeN) :
    cnnaMemory_hiddenReadEnergy p a (fun k => omegaHaarCompletion_reflection p (cuts k)) Y n +
      E (cnnaMemory_hiddenRun p a (fun k => omegaHaarCompletion_reflection p (cuts k)) Y n) = E Y :=
  cnnaMemory_variable_return_budget p a _ (fun k => omegaHaarCompletion_reflection_energy p (cuts k)) Y n
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaMemory_sector_return
#print axioms LocalStar.Rootless.cnnaMemory_iter
#print axioms LocalStar.Rootless.cnnaMemory_forcing
#print axioms LocalStar.Rootless.cnnaMemory_residual_add
#print axioms LocalStar.Rootless.cnnaMemory_exact_eliminate
#print axioms LocalStar.Rootless.cnnaMemory_returnEnergy
#print axioms LocalStar.Rootless.cnnaMemory_return_budget
#print axioms LocalStar.Rootless.cnnaMemory_hiddenRun
#print axioms LocalStar.Rootless.cnnaMemory_hiddenReadEnergy
#print axioms LocalStar.Rootless.cnnaMemory_variable_return_budget
#print axioms LocalStar.Rootless.cnnaMemory_reflection_return_budget
