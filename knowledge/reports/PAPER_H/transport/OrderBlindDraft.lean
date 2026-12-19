import OtherRootDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.OrderBlind
open RootLayer OtherRoot

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "it" => UnaryPath.iterate

theorem intertwines {Y : Type} (F G : Y → Y) (x : Y) (h : G x = x) (n : TreeN) :
    G (it (fun z => F (G z)) n x) = it (fun z => G (F z)) n x := by
  induction n with
  | nil => exact h
  | cons j k ih =>
    cases j
    exact congrArg (fun z => G (F z)) ih

theorem same (p : N) (F G : H p → H p) (x : H p) (h : G x = x)
    (hi : ∀ y z, B p (G y) (G z) = B p y z) (n : TreeN) :
    B p (it (fun z => F (G z)) n x) x = B p (it (fun z => G (F z)) n x) x := by
  have he := hi (it (fun z => F (G z)) n x) x
  rw [intertwines F G x h n,h] at he
  exact he.symm

def twice (p u : N) (b m : TreeN) (x : H p) :=
  move p u b m (move p u b m x)

theorem lower_fixes (p u : N) (i m l : TreeN) :
    twice p (omegaStep o u i) m l (U p (u,i)) = U p (u,i) := by
  have he : move p (omegaStep o u i) m l (U p (u,i)) = U p (u,i) := by
    rw [move,rebase_unit,outside_fixed _ _ _ _ _ (omega_not_inCone_child_parent o u i),rebase_unit]
  rw [twice,he,he]

theorem paired_orders (p u : N) (i b m l n : TreeN) :
    let F := twice p u b m
    let G := twice p (omegaStep o u i) m l
    r164EdgeCoord p (it (fun z => F (G z)) n (U p (u,i))) (u,i) =
      r164EdgeCoord p (it (fun z => G (F z)) n (U p (u,i))) (u,i) := by
  exact same p (twice p u b m) _ _ (lower_fixes p u i m l)
    (fun y z => by unfold twice; rw [move_pair,move_pair]) n

end LocalStar.Rootless.OrderBlind
