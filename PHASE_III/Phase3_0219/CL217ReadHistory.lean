import Phase3_0219.CL217EqualEnergy
-- CL-217 (claim 8979821f1a494eeca003083b2bdc8f4d): accepted candidate file candidates/CL-217/8979821f1a494eeca003083b2bdc8f4d/ReadHistory.lean, body verbatim; integrated as native module Phase3_0219.CL217ReadHistory; import lines renamed to integrated module names.

namespace LocalStar.Rootless.ReadHistory
open RegionalRigidity

variable (p : OmegaNode TreeN.zero)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "I" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize p
local notation "W" => omegaHaarCompletion_responseStep p
local notation "U" => omegaHaarCompletion_responseIterate p
local notation "s" => TreeN.succ

def advance (a d : I) (n : TreeN) (r : H × H) : H × H :=
  UnaryPath.iterate (update p a d) n r

theorem advance_exact (a d : I) (n : TreeN) (x : H) :
    twoRead p a d (U a d n x) = advance p a d n (twoRead p a d x) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change twoRead p a d (W a d (U a d n x)) =
      update p a d (advance p a d n (twoRead p a d x))
    rw [one_update, ih]

theorem read_after (a d : I) (n : TreeN) (x : H) :
    P a (U a d n x) = (advance p a d n (twoRead p a d x)).1 :=
  congrArg Prod.fst (advance_exact p a d n x)

theorem agree_forever (a d : I) (x y : H)
    (h₀ : P a x = P a y) (h₁ : P a (W a d x) = P a (W a d y)) :
    ∀ n : TreeN, P a (U a d n x) = P a (U a d n y) := by
  have h : twoRead p a d x = twoRead p a d y := by
    unfold twoRead
    rw [h₀, h₁]
  intro n
  rw [read_after, read_after, h]

end LocalStar.Rootless.ReadHistory
