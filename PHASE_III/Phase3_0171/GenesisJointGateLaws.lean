import Phase3_0170.GenesisJointComposition

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "K" => p3arK
local notation "J" => p3mxL

theorem ff_joint_swap_selfAdjoint (p : N) (d x y : H p) :
    B p x (ffJointSwap p d y) = B p (ffJointSwap p d x) y := by
  unfold ffJointSwap p3jrDyad
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_comm p x d,mul_comm (B p d y) (B p d x)]

theorem ff_joint_gate_involutive (p : N) (z : TreeZ) (b n : TreeN) (x : H p) :
    ffJointGate p z b n (ffJointGate p z b n x) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  let d := D p (ffJointDefect p z b false n) (ffJointDefect p z b true n)
  change B p y (ffJointSwap p d (ffJointGate p z b n x)) = B p y x
  rw [ff_joint_swap_selfAdjoint]
  exact ff_joint_gate_pair p z b n y x

theorem ff_joint_gate_repeat_dark (p : N) (z : TreeZ) (b n : TreeN) :
    let V := ffJointGate p z b n
    let x := ffJointDefect p z b false n
    K p (z+TreeZ.oneZ) b (V (V x)) = Z p := by
  dsimp only
  rw [ff_joint_gate_involutive,ff_joint_pointer_dark]

theorem ff_joint_double_gate_pointer (p : N) (z : TreeZ) (b n m i : TreeN) :
    K p (z+TreeZ.oneZ) b
        (ffJointGate p z b m (ffJointGate p z b n (ffJointDefect p z b false i))) =
      if n=i ∧ m=i then Z p else
        if n=i ∨ m=i then ffJointDefect p z b true i else Z p := by
  by_cases hn : n=i
  · subst n
    rw [ff_joint_gate_select]
    by_cases hm : m=i
    · subst m
      have hh := ff_joint_gate_involutive p z b i (ffJointDefect p z b false i)
      rw [ff_joint_gate_select] at hh
      rw [hh,ff_joint_pointer_dark,ite_eq_left ⟨rfl,rfl⟩]
    · rw [ff_joint_gate_pass p z b m i hm true,ff_joint_pointer_fixed,
        ite_eq_right (show ¬(i=i ∧ m=i) from fun h => hm h.2),ite_eq_left (Or.inl rfl)]
  · rw [ff_joint_gate_pass p z b n i hn false,ff_joint_gate_pointer,
      ite_eq_right (show ¬(n=i ∧ m=i) from fun h => hn h.1)]
    by_cases hm : m=i
    · rw [ite_eq_left hm,ite_eq_left (Or.inr hm)]
    · rw [ite_eq_right hm,ite_eq_right (fun h => h.elim hn hm)]


end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_swap_selfAdjoint
#print axioms LocalStar.Rootless.ff_joint_gate_involutive
#print axioms LocalStar.Rootless.ff_joint_gate_repeat_dark
#print axioms LocalStar.Rootless.ff_joint_double_gate_pointer
