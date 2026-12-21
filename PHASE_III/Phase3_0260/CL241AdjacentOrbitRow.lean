import Phase3_0260.CL241AdjacentOrbitCoordinates

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitRow
open Energy SComplex AdjacentBalancedSpan

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "J" k => Child (r248Arity k)
local notation "C" => r164EdgeCoord
local notation "E" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "branch" => omegaStep o

private theorem unitFlowRow (u : N) (k : TreeN) (i j : J k) :
    C u (p3ckUnitFlow u (branch u j.idx) k) (u,i.idx) = TreeR.ofQ (pt i j) := by
  by_cases h : j = i
  · subst j
    rw [pt_self,TreeR.ofQ_one]
    have h := p3ck_unit_flow_incoming u (branch u i.idx) k
    rwa [omegaParent_step,omegaIncoming_step] at h
  · have hb := p3ck_tail_off_cone u (branch u j.idx) k (u,i.idx)
      (omega_not_inCone_child_parent o u j.idx)
    unfold p3ckFlowTail r164EdgeCoord at hb
    rw [omegaParent_step,omegaIncoming_step,omegaHaarCompletion_pair_difference_left] at hb
    have hc : (u,j.idx) ≠ (u,i.idx) := fun he => h (Child.ext (congrArg Prod.snd he))
    rw [r163EdgeUnit_pair_distinct u (u,j.idx) (u,i.idx) (Ne.symm hc),neg_zero,add_zero] at hb
    rw [pt_ne h,TreeR.ofQ_zero]
    exact hb

theorem branchFlowRow (u : N) (k : TreeN) (a : (J k) → QStar) (i : J k) :
    C u (branchFlow u k a) (u,i.idx) = TreeR.ofQ (a i) := by
  unfold branchFlow r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm u (p3bFiniteLinearSum u _ _ _),p3b_finite_linear_sum_pair]
  rw [← SComplex.sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i) (fun _ => TreeR.ofQ (a i))]
  apply SComplex.sumRL_congr
  intro j _
  rw [omegaHaarCompletion_pair_comm u (U u (u,i.idx))]
  change TreeR.ofQ (a j) * C u (p3ckUnitFlow u (branch u j.idx) k) (u,i.idx) = _
  rw [unitFlowRow]
  by_cases h : j = i
  · subst j
    rw [pt_self,TreeR.ofQ_one,one_mul,mul_one]
  · rw [pt_ne h,TreeR.ofQ_zero,mul_zero,zero_mul]

end LocalStar.Rootless.AdjacentOrbitRow
