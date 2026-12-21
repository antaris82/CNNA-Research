import Phase3_0260.CL241AdjacentNarrowSplit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitCoordinates
open Energy SComplex AdjacentBalancedSpan AdjacentNarrowSplit

local notation "N" => OmegaNode TreeN.zero
local notation "C" => r164EdgeCoord
local notation "E" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "branch" => omegaStep TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "o" => TreeN.zero

private theorem mixedGapCoord (u : N) (k d : TreeN) (a : (J k) → QStar)
    (f : OmegaOrientedEdge o) :
    C u (mixedGap u k d a) f =
      SComplex.sumRL (Child.enum (r248Arity k)) (fun j =>
        TreeR.ofQ (a j) * (C u (T u (branch u j.idx) k) f +
          -C u (T u (branch u j.idx) d) f)) := by
  unfold mixedGap r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm u (p3bFiniteLinearSum u _ _ _),p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro j _
  rw [omegaHaarCompletion_pair_comm u (U u f),omegaHaarCompletion_pair_difference_left]

theorem mixedGapFirstRowZero (u : N) (k d : TreeN) (a : (J k) → QStar) (i : TreeN) :
    C u (mixedGap u k d a) (u,i) = 𝟘 := by
  rw [mixedGapCoord]
  have h (j : J k) :
      TreeR.ofQ (a j) * (C u (T u (branch u j.idx) k) (u,i) +
          -C u (T u (branch u j.idx) d) (u,i)) = 𝟘 := by
    have hc := omega_not_inCone_child_parent o u j.idx
    rw [p3ck_tail_off_cone u (branch u j.idx) k (u,i) hc,
      p3ck_tail_off_cone u (branch u j.idx) d (u,i) hc,neg_zero,add_zero,mul_zero]
  exact SComplex.sumRL_eq_zero _ (fun j _ => h j)

theorem mixedGapChildCone (u : N) (k d : TreeN) (a : (J k) → QStar) (i : J k)
    (f : OmegaOrientedEdge o) (hf : OmegaInCone o (branch u i.idx) f.1) :
    C u (mixedGap u k d a) f =
      TreeR.ofQ (a i) * (C u (T u (branch u i.idx) k) f + -C u (T u (branch u i.idx) d) f) := by
  rw [mixedGapCoord]
  rw [← SComplex.sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i)
    (fun _ => TreeR.ofQ (a i) * (C u (T u (branch u i.idx) k) f + -C u (T u (branch u i.idx) d) f))]
  apply SComplex.sumRL_congr
  intro j _
  by_cases h : j = i
  · subst j
    rw [pt_self,TreeR.ofQ_one,one_mul]
  · have hn : ¬ OmegaInCone o (branch u j.idx) f.1 := by
      intro hj
      apply p3ck_equal_depth_cones_disjoint u k ([j] : R248Word k) [i] rfl _ f.1 hj hf
      intro he
      cases he
      exact h rfl
    rw [p3ck_tail_off_cone u (branch u j.idx) k f hn,p3ck_tail_off_cone u (branch u j.idx) d f hn,
      pt_ne h,TreeR.ofQ_zero,zero_mul,neg_zero,add_zero,mul_zero]

end LocalStar.Rootless.AdjacentOrbitCoordinates
