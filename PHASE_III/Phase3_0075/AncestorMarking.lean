import Phase3_0074.FixedMarking
import Rootless_Ends.H1bBackwardEnd
import Phase3_0074.DisjointMarkingFit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "N" => p3boMarkedNormal p
local notation "C" => r164EdgeCoord p

theorem p3by_marked_swap_pair (v : OmegaNode TreeN.zero) (c d : TreeN) (cs : List TreeN) (X : H) :
    E X (omegaHaarCompletion_difference p (N v (c::cs)) (N v (d::cs))) = C X (v,c) + -C X (v,d) := by
  rw [omegaHaarCompletion_pair_difference_right,p3bx_marked_pair_formula,p3bx_marked_pair_formula]
  change (-C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
    (C X (v,c) + SComplex.sumRL (omegaMarkedStarEdges v cs) (C X))) +
    -(-C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
    (C X (v,d) + SComplex.sumRL (omegaMarkedStarEdges v cs) (C X))) = _
  let a := C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  let t := SComplex.sumRL (omegaMarkedStarEdges v cs) (C X)
  change (-a+(C X (v,c)+t)) + -(-a+(C X (v,d)+t)) = _
  rw [neg_add,neg_neg,add_add_add_comm (-a) (C X (v,c)+t) a (-(C X (v,d)+t)),neg_add_cancel,zero_add,
    neg_add,add_add_add_comm (C X (v,c)) t (-C X (v,d)) (-t),add_neg_cancel,add_zero]

theorem p3by_marked_parent_factor (v : OmegaNode TreeN.zero) (X : H) (q : TreeN)
    (h : ∀ cs : List TreeN, NodupL cs → countL cs = TreeN.succ q → E X (N v cs) = 𝟘)
    (c : TreeN) : C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) =
      TreeR.ofQ (natCast (TreeN.succ q)) * C X (v,c) := by
  let cs := omegaFreshChildFamily [] (TreeN.succ q)
  have hh := h cs (omegaFreshChildFamily_nodup [] _) (omegaFreshChildFamily_count [] _)
  rw [p3bx_marked_pair_formula] at hh
  have hs : SComplex.sumRL (omegaMarkedStarEdges v cs) (C X) =
      TreeR.ofQ (natCast (TreeN.succ q)) * C X (v,c) := by
    calc
      _ = SComplex.sumRL (omegaMarkedStarEdges v cs) (fun _ => C X (v,c) * 𝟙) := by
        apply SComplex.sumRL_congr
        intro f hf
        obtain ⟨d,_,he⟩ := inL_mapL_inv hf
        rw [he,mul_one]
        exact p3bx_equal_child_coordinates p v X q h d c
      _ = _ := by
        rw [SComplex.sumRL_mul_left,r164RealSumOnes]
        unfold omegaMarkedStarEdges
        rw [countL_mapL,omegaFreshChildFamily_count,mul_comm]
  rw [hs,add_comm] at hh
  exact (CRing.eq_of_add_neg_eq_zero hh).symm

theorem p3by_ancestor_coordinate_step (v : OmegaNode TreeN.zero) (X : H) (q : TreeN)
    (h : ∀ v cs, NodupL cs → countL cs = TreeN.succ q → E X (N v cs) = 𝟘) (n : TreeN) :
    C X (omegaParent TreeN.zero (omegaParentIter TreeN.zero v (TreeN.succ n)),
      omegaIncoming TreeN.zero (omegaParentIter TreeN.zero v (TreeN.succ n))) =
      TreeR.ofQ (natCast (TreeN.succ q)) * C X (omegaParent TreeN.zero (omegaParentIter TreeN.zero v n),
      omegaIncoming TreeN.zero (omegaParentIter TreeN.zero v n)) := by
  rw [omegaParentIter_succ]
  exact p3by_marked_parent_factor p _ X q (h _) _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3by_marked_swap_pair
#print axioms LocalStar.Rootless.p3by_marked_parent_factor
#print axioms LocalStar.Rootless.p3by_ancestor_coordinate_step
