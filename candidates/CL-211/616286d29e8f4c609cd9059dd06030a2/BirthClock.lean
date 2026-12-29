import BirthOrientation
import Phase3_0212.C109Main

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.FirstBirth
open Energy FTree Ground

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "s" => TreeN.succ

def adjacentData (o : N) (b : TreeN) (x : Child (r248Arity b)) :=
  r252PathData o b (s b) (TreeN.lt_succ_self b) x []

theorem adjacent_phase_matches (o : N) (b : TreeN) (x : Child (r248Arity b)) :
    r240ModeCoord (adjacentData o b x).l (adjacentData o b x).r =
      ffFoilAdjacentCoord b := rfl

theorem chronological_double_actual (o : N) (b : TreeN) (x : Child (r248Arity b))
    (u v : F) :
    let D := adjacentData o b x
    let R := omegaHaarCompletion_responseStep o (r249Deep o b (s b) [x]) (r249Base o b)
    let z := r173RotationMul (c109Q b) (u,v)
    R (R (p3mInnovationFrame D u v)) = p3mInnovationFrame D z.1 z.2 := by
  dsimp only
  rw [chronological_double, adjacent_phase_matches]
  rfl

theorem doubled_phase_sign (b : TreeN) (x : Child (r248Arity b)) :
    (𝟘 : F) ≤ (c109Q b).1 ∧ (𝟘 : F) < -(c109Q b).2 ∧
      r173RotationUnit (c109Q b) := by
  obtain ⟨hr,_,hu,_⟩ := c109_Q_data b x
  refine ⟨?_,?_,hu⟩
  · rw [hr,← ofQ_zero]
    exact ofQ_le_ofQ (c109_rational_bounds b).1
  · have h := TreeR.lt_trans TreeR.zero_lt_one (c109_sweep b x)
    rw [mul_comm] at h
    have hp : (𝟘 : F) < ofQ (natCast (r248Arity b)) := by
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ (natCast_pos (TreeN.zero_lt_succ _))
    exact c109_pos_of_mul_pos hp h

end LocalStar.Rootless.FirstBirth
