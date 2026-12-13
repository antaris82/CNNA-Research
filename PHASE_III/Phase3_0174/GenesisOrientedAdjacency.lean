import Phase3_0174.GenesisDtNOrientation
import Phase3_0053.FiniteDensity

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "U" => r163EdgeUnit

def ffGenesisAdjacentWedge (p v : N) (c : TreeN) (x : H p) : H p :=
  D p (r184Outer p (U p (v,TreeN.succ c)) (U p (v,c)) x)
      (r184Outer p (U p (v,c)) (U p (v,TreeN.succ c)) x)

theorem ff_dtn_adjacent_history (p v : N) {b : TreeN} (i j : Child b)
    (h : j.idx = TreeN.succ i.idx) (x : H p) :
    ffGenesisDtNJ p v i j x = ffGenesisAdjacentWedge p v i.idx x := by
  unfold ffGenesisDtNJ ffGenesisAdjacentWedge
  rw [h]

theorem ff_dtn_adjacent_wedge_pair (p v : N) (c : TreeN) (x y : H p) :
    B p x (ffGenesisAdjacentWedge p v c y) =
      B p x (U p (v,TreeN.succ c)) * B p y (U p (v,c)) +
        -(B p x (U p (v,c)) * B p y (U p (v,TreeN.succ c))) := by
  unfold ffGenesisAdjacentWedge r184Outer
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (U p (v,c)) y,
    omegaHaarCompletion_pair_comm p (U p (v,TreeN.succ c)) y,
    mul_comm (B p y (U p (v,c))),mul_comm (B p y (U p (v,TreeN.succ c)))]

theorem ff_dtn_adjacent_wedge_skew (p v : N) (c : TreeN) (x y : H p) :
    B p x (ffGenesisAdjacentWedge p v c y) = -B p y (ffGenesisAdjacentWedge p v c x) := by
  rw [ff_dtn_adjacent_wedge_pair,ff_dtn_adjacent_wedge_pair,neg_add,neg_neg,
    mul_comm (B p y (U p (v,TreeN.succ c))),mul_comm (B p y (U p (v,c))),add_comm]

def ffGenesisAdjacentSum (p : N) (F : List (OmegaOrientedEdge o)) (x : H p) : H p :=
  match F with
  | [] => omegaHaarCompletion_zero p
  | e::G => A p (ffGenesisAdjacentWedge p e.1 e.2 x) (ffGenesisAdjacentSum p G x)

theorem ff_dtn_adjacent_sum_skew (p : N) (F : List (OmegaOrientedEdge o)) (x y : H p) :
    B p x (ffGenesisAdjacentSum p F y) = -B p y (ffGenesisAdjacentSum p F x) := by
  induction F with
  | nil =>
    change B p x (omegaHaarCompletion_zero p) = -B p y (omegaHaarCompletion_zero p)
    rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  | cons e G ih =>
    change B p x (A p (ffGenesisAdjacentWedge p e.1 e.2 y) (ffGenesisAdjacentSum p G y)) =
      -B p y (A p (ffGenesisAdjacentWedge p e.1 e.2 x) (ffGenesisAdjacentSum p G x))
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      ff_dtn_adjacent_wedge_skew,ih,neg_add]

#print axioms LocalStar.Rootless.ff_dtn_adjacent_history
#print axioms LocalStar.Rootless.ff_dtn_adjacent_wedge_pair
#print axioms LocalStar.Rootless.ff_dtn_adjacent_wedge_skew
#print axioms LocalStar.Rootless.ff_dtn_adjacent_sum_skew

end LocalStar.Rootless
