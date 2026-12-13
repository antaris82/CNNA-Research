import Phase3_0178.GenesisCellObservability

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "U" => omegaHaarCompletion_responseStep
local notation "I" => cnnaMemory_iter
local notation "A" => (fun (p : N) (a d : OmegaHaarAnchorIndex) (x : H p) => P p a (U p a d x))
local notation "C" => (fun (p : N) (a d : OmegaHaarAnchorIndex) (x : H p) => Q p a (U p a d x))

private theorem ffFactor_region_iter (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (n : TreeN) : P p a (I p (A p a d) n x) = I p (A p a d) n x := by
  cases n with
  | nil => exact hx
  | cons u n =>
    cases u
    change P p a (P p a (U p a d (I p (A p a d) n x))) = P p a (U p a d (I p (A p a d) n x))
    exact omegaHaarCompletion_reminimize_idem p a _

theorem ff_cell_history_factor (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (n : TreeN) :
    C p a d (I p (A p a d) n x) = I p (C p a d) n (C p a d x) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change C p a d (A p a d (I p (A p a d) n x)) = C p a d (I p (C p a d) n (C p a d x))
    calc
      _ = C p a d (C p a d (I p (A p a d) n x)) :=
        ff_cell_cross_intertwine p a d _ (ffFactor_region_iter p a d x hx n)
      _ = _ := congrArg (C p a d) ih

theorem ff_cell_history_eq_iff (p : N) (a d : OmegaHaarAnchorIndex) (x y : H p)
    (hx : P p a x = x) (hy : P p a y = y) :
    (∀ n : TreeN, C p a d (I p (A p a d) n x) = C p a d (I p (A p a d) n y)) ↔
    C p a d x = C p a d y := by
  constructor
  · intro he
    exact he TreeN.zero
  · intro he n
    calc
      _ = I p (C p a d) n (C p a d x) := ff_cell_history_factor p a d x hx n
      _ = I p (C p a d) n (C p a d y) := congrArg (I p (C p a d) n) he
      _ = _ := (ff_cell_history_factor p a d y hy n).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cell_history_factor
#print axioms LocalStar.Rootless.ff_cell_history_eq_iff
