import Phase3_0260.CL241MixedRadialGram
import Phase3_0087.FrontierFlow
import Phase3_0148.GenesisEdgePreparation
import Phase3_0120.BranchAccess

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.MixedChildProjection
open Energy MixedRadialGram SComplex PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" p => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "T" => p3ckFlowTail
private abbrev branch (u : N) (c : TreeN) := omegaStep TreeN.zero u c
private abbrev anchor (u : N) (c b : TreeN) := OmegaHaarAnchorIndex.mk (branch u c) b
local notation "J" k => Child (r248Arity k)
local notation "A" k => omegaSelectedChildIndices (TreeN.succ k)

theorem siblingTailPair (p u : N) (b d i j : TreeN) (hne : i ≠ j) :
    E p (T p (branch u i) b) (T p (branch u j) d) = 𝟘 := by
  apply p3ck_disjoint_coordinate_pair p _ _ (u,i)
  intro f
  cases p3gp_sibling_disjoint u b d i j hne f with
  | inl hi => exact Or.inl (p3ck_tail_off_cut p _ b f hi)
  | inr hj => exact Or.inr (p3ck_tail_off_cut p _ d f hj)

theorem otherChildProjectsTailToZero (p u : N) (b d i j : TreeN) (hne : i ≠ j) :
    P p (anchor u j d) (T p (branch u i) b) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro X
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right]
  apply p3ck_disjoint_coordinate_pair p _ _ (u,i)
  intro f
  cases p3gp_sibling_disjoint u b d i j hne f with
  | inl hi => exact Or.inr (p3ck_tail_off_cut p _ b f hi)
  | inr hj =>
    apply Or.inl
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero p _ X f hj

theorem childSumTail (u : N) (k b d : TreeN) (i : J k)
    (hsub : ∀ c, InL c (A b) → InL c (A d)) :
    p3bFiniteLinearSum u (Child.enum (r248Arity k))
        (fun j => P u (r249Deep u k d [j]) (T u (branch u i.idx) b)) (fun _ => 𝟙) =
      D u (T u (branch u i.idx) b) (T u (branch u i.idx) d) := by
  let Y := D u (T u (branch u i.idx) b) (T u (branch u i.idx) d)
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [p3b_finite_linear_sum_pair]
  change sumRL (Child.enum (r248Arity k))
    (fun j => (𝟙 : TreeR QStar) * E u X (P u (r249Deep u k d [j]) (T u (branch u i.idx) b))) = E u X Y
  rw [← sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i) (fun _ => E u X Y)]
  apply sumRL_congr
  intro j _
  rw [one_mul]
  by_cases h : i = j
  · subst j
    rw [pt_self,ofQ_one,one_mul]
    change E u X (P u (anchor u i.idx d) (T u (branch u i.idx) b)) = E u X Y
    rw [largerProjectionOfTail u (branch u i.idx) b d hsub]
  · have hh : i.idx ≠ j.idx := fun he => h (Child.ext he)
    change E u X (P u (anchor u j.idx d) (T u (branch u i.idx) b)) = _
    rw [otherChildProjectsTailToZero u u b d i.idx j.idx hh,omegaHaarCompletion_pair_zero_right,
      pt_ne (fun he => h he.symm),ofQ_zero,zero_mul]


theorem parentFixesWithinChildDifference (u : N) (k b : TreeN) (i : J k)
    (hsub : ∀ c, InL c (A b) → InL c (A k)) :
    P u (r249Base u k) (D u (T u (branch u i.idx) b) (T u (branch u i.idx) k)) =
      D u (T u (branch u i.idx) b) (T u (branch u i.idx) k) := by
  let X := D u (T u (branch u i.idx) b) (T u (branch u i.idx) k)
  have hc : P u (anchor u i.idx k) X = X := mixedTailFixedByLarger u (branch u i.idx) b k hsub
  have hn : OmegaHaarAnchorLE (anchor u i.idx k) (r249Base u k) :=
    ⟨TreeN.le_refl _,OmegaSelectedWordReach.next u OmegaSelectedWordReach.origin i⟩
  change P u (r249Base u k) X = X
  calc
    P u (r249Base u k) X = P u (r249Base u k) (P u (anchor u i.idx k) X) := congrArg (P u (r249Base u k)) hc.symm
    _ = P u (anchor u i.idx k) X := omegaHaarCompletion_reminimize_nested_up u _ _ hn X
    _ = X := hc


theorem childSumEnteringEdgeZero (u : N) (k d c : TreeN) :
    p3bFiniteLinearSum u (Child.enum (r248Arity k))
        (fun j => P u (r249Deep u k d [j]) (r163EdgeUnit u (u,c))) (fun _ => 𝟙) = Z u := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_zero_right]
  apply sumRL_eq_zero
  intro j _
  have hz : P u (r249Deep u k d [j]) (r163EdgeUnit u (u,c)) = Z u := by
    apply p3dr_omitted_edge_unit
    intro n hn
    exact omega_not_inCone_child_parent TreeN.zero u j.idx (r227_cut_parent_in_cone _ _ n _ hn)
  rw [hz,omegaHaarCompletion_pair_zero_right,mul_zero]


theorem childOfParentImageOfWideTailZero (u : N) (k d : TreeN) (i j : J k)
    (hkd : TreeN.PathLE k d) :
    P u (r249Deep u k k [j]) (P u (r249Base u k) (T u (branch u i.idx) d)) = Z u := by
  have hn : OmegaHaarAnchorLE (r249Deep u k k [j]) (r249Base u k) :=
    ⟨TreeN.le_refl _,OmegaSelectedWordReach.next u OmegaSelectedWordReach.origin j⟩
  rw [omegaHaarCompletion_reminimize_nested_down u _ _ hn]
  by_cases h : i = j
  · subst j
    exact smallerProjectionOfTail u (branch u i.idx) k d hkd
  · exact otherChildProjectsTailToZero u u d k i.idx j.idx (fun he => h (Child.ext he))

end LocalStar.Rootless.MixedChildProjection
