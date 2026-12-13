import Phase3_0087.RadialFlowTail
import Phase3_0083.SectorCutModulus
import Rootless_Global.G440SelectedConeLaminarity
import Phase3_0002.Independence
import LocalStar.GroundLevels

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p

theorem p3ck_disjoint_coordinate_pair (X Y : H) (e : OmegaOrientedEdge TreeN.zero)
    (h : ∀ f, coord X f = 𝟘 ∨ coord Y f = 𝟘) : E X Y = 𝟘 := by
  have hz : ∀ f, omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p X).potential f *
      omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p Y).potential f = 𝟘 := by
    intro f
    rw [← r164EdgeCoord_drop p X f,← r164EdgeCoord_drop p Y f]
    cases h f with
    | inl hx => rw [hx,zero_mul]
    | inr hy => rw [hy,mul_zero]
  rw [r163Completion_pair_singleEdge p X Y e (fun f _ => hz f),hz e]

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "coord" => r164EdgeCoord p
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "node" => omegaSelectedWordNode TreeN.zero root
local notation "tail" => (fun w : Word (Child q) => p3ckFlowTail p (node w) b)
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "k" => ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b)))

theorem p3ck_tail_off_cone (f : OmegaOrientedEdge TreeN.zero)
    (hf : ¬ OmegaInCone TreeN.zero root f.1) : coord (p3ckFlowTail p root b) f = 𝟘 := by
  apply p3ck_tail_off_cut
  intro n hn
  exact hf (omegaSelectedDescendant_inCone root (omegaSelectedChildIndices (TreeN.succ b)) f.1
    (p3cg_cut_endpoints root b f n hn).1)

private theorem equalDepthSuffix (u v t : Word (Child q))
    (hd : Word.depth u = Word.depth v) (he : u = appL t v) : u = v := by
  have ht : Word.depth t + Word.depth v = TreeN.zero + Word.depth v := by
    rw [← WordAlg.depth_appL,← he,TreeN.zero_add,hd]
  have hz : t = [] := Ground.depth_eq_zero (TreeN.add_right_cancel ht)
  exact he.trans (congrArg (fun s => appL s v) hz)

theorem p3ck_equal_depth_cones_disjoint (u v : Word (Child q))
    (hd : Word.depth u = Word.depth v) (hne : u ≠ v) (x : OmegaNode TreeN.zero)
    (hu : OmegaInCone TreeN.zero (node u) x) (hv : OmegaInCone TreeN.zero (node v) x) : False := by
  cases omegaSelectedCone_overlap_comparable TreeN.zero root u v x hu hv with
  | inl h =>
    obtain ⟨t,ht⟩ := h
    exact hne (equalDepthSuffix b u v t hd ht)
  | inr h =>
    obtain ⟨t,ht⟩ := h
    exact hne (equalDepthSuffix b v u t hd.symm ht).symm

theorem p3ck_frontier_tail_pair (u v : Word (Child q))
    (hd : Word.depth u = Word.depth v) (hne : u ≠ v) : E (tail u) (tail v) = 𝟘 := by
  apply p3ck_disjoint_coordinate_pair p _ _ e0
  intro f
  letI : Decidable (OmegaInCone TreeN.zero (node u) f.1) := omegaConeDecidable (node u) f.1
  by_cases hu : OmegaInCone TreeN.zero (node u) f.1
  · exact Or.inr (p3ck_tail_off_cone p (node v) b f (fun hv =>
      p3ck_equal_depth_cones_disjoint root b u v hd hne f.1 hu hv))
  · exact Or.inl (p3ck_tail_off_cone p (node u) b f hu)

theorem p3ck_tail_zero_main_cut (N : TreeN) (w : Word (Child q)) (hw : Word.depth w = N)
    (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (p3cgSectorCut root b N)) : coord (tail w) f = 𝟘 := by
  change f = e0 ∨ InL f (omegaSectorEdgeCut TreeN.zero root q N) at hf
  cases hf with
  | inl he =>
    rw [he]
    apply p3ck_tail_off_cone
    intro h
    have hc := omegaSelectedDescendant_inCone root (omegaSelectedChildIndices (TreeN.succ b)) (node w)
      (omegaRegularSectorNode_selected root (TreeN.succ b) w)
    have hp := omegaConfluentCone_trans root (node w) (omegaParent TreeN.zero root) hc h
    have hn := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
    rw [omegaStep_parent] at hn
    exact hn hp
  | inr he =>
    obtain ⟨u,c,hu,heq⟩ := omegaSectorEdgeCut_member TreeN.zero root q N f he
    rw [heq]
    apply p3ck_tail_off_cone
    intro h
    change OmegaInCone TreeN.zero (node w) (node u) at h
    obtain ⟨t,ht⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root w u).mp h
    have hd : TreeN.PathLE N (Word.depth u) := by
      rw [← hw,ht,WordAlg.depth_appL]
      exact TreeN.le_add_left _ _
    exact TreeN.not_lt_of_le hd hu

def p3ckFrontierTailSum (N : TreeN) (a : Word (Child q) → TreeR QStar) : H :=
  p3bFiniteLinearSum p (Ground.levelL q N) tail a

theorem p3ck_frontier_sum_cut_zero (N : TreeN) (a : Word (Child q) → TreeR QStar)
    (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (p3cgSectorCut root b N)) :
    coord (p3ckFrontierTailSum p root b N a) f = 𝟘 := by
  unfold r164EdgeCoord p3ckFrontierTailSum
  rw [omegaHaarCompletion_pair_comm p _ (r163EdgeUnit p f),p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro w hw
  rw [omegaHaarCompletion_pair_comm p (r163EdgeUnit p f) (tail w)]
  change a w * coord (tail w) f = 𝟘
  rw [p3ck_tail_zero_main_cut p root b N w ((Ground.mem_levelL N w).mp hw) f hf,mul_zero]

theorem p3ck_frontier_sum_energy (N : TreeN) (a : Word (Child q) → TreeR QStar) :
    E (p3ckFrontierTailSum p root b N a) (p3ckFrontierTailSum p root b N a) =
      SComplex.sumRL (Ground.levelL q N) (fun w => a w * (a w * TreeR.ofQ (inv k + -𝟙))) := by
  unfold p3ckFrontierTailSum
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro w hw
  rw [omegaHaarCompletion_pair_comm p (p3bFiniteLinearSum p (Ground.levelL q N) tail a) (tail w)]
  have ho : ∀ u v, InL u (Ground.levelL q N) → InL v (Ground.levelL q N) → u ≠ v → E (tail u) (tail v) = 𝟘 := by
    intro u v hu hv hn
    exact p3ck_frontier_tail_pair p root b u v (((Ground.mem_levelL N u).mp hu).trans ((Ground.mem_levelL N v).mp hv).symm) hn
  rw [p3b_orthogonal_coefficient p (Ground.levelL q N) (Ground.nodup_levelL N) tail a ho w hw,p3ck_tail_energy]

def p3ckFrontierExtension (N : TreeN) (X : H) : H :=
  omegaHaarCompletion_add p X (p3ckFrontierTailSum p root b N (fun w =>
    coord X (omegaParent TreeN.zero (node w),omegaIncoming TreeN.zero (node w))))

theorem p3ck_frontier_extension_cut (N : TreeN) (X : H) (f : OmegaOrientedEdge TreeN.zero)
    (hf : InL f (p3cgSectorCut root b N)) : coord (p3ckFrontierExtension p root b N X) f = coord X f := by
  unfold p3ckFrontierExtension r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left]
  change coord X f + coord (p3ckFrontierTailSum p root b N _) f = coord X f
  rw [p3ck_frontier_sum_cut_zero p root b N _ f hf,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ck_disjoint_coordinate_pair
#print axioms LocalStar.Rootless.p3ck_tail_off_cone
#print axioms LocalStar.Rootless.p3ck_equal_depth_cones_disjoint
#print axioms LocalStar.Rootless.p3ck_frontier_tail_pair
#print axioms LocalStar.Rootless.p3ck_tail_zero_main_cut
#print axioms LocalStar.Rootless.p3ckFrontierTailSum
#print axioms LocalStar.Rootless.p3ck_frontier_sum_cut_zero
#print axioms LocalStar.Rootless.p3ck_frontier_sum_energy
#print axioms LocalStar.Rootless.p3ckFrontierExtension
#print axioms LocalStar.Rootless.p3ck_frontier_extension_cut
