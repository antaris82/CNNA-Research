import Phase3_0085.GroundedNormalAction
import Phase3_0072.NestedGalerkin

open CSR CRing TField TOField FinSum ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree Shunt

section
variable (q N : TreeN)

def p3ciGalerkinPotential (j : Word (Child q) → QStar) : FinPot q :=
  Energy.zext N (p3chRootGroundSolve q N j)

theorem p3ci_galerkin_potential_vanish (j : Word (Child q) → QStar) :
    VanishFrom (p3ciGalerkinPotential q N j).fn (TreeN.succ N) := by
  intro w hw
  have hn : ¬ InL w (Tfull q N).verts := fun hm =>
    TreeN.not_lt_of_le ((Tfull_mem N w).mp hm) (TreeN.lt_of_succ_le hw)
  change ind (memB w (ballL q N)) * p3chRootGroundSolve q N j w = 𝟘
  rw [memB_false (show ¬ InL w (ballL q N) from hn),ind_false,zero_mul]

private theorem maxDepthBound (l : List (Word (Child q)))
    (hl : ∀ w, InL w l → TreeN.PathLE (Word.depth w) N) : TreeN.PathLE (Ground.maxDepth l) N := by
  induction l with
  | nil => exact TreeN.zero_le N
  | cons w l ih =>
    have hw := hl w (Or.inl rfl)
    have ht := ih (fun v hv => hl v (Or.inr hv))
    change TreeN.PathLE (Ground.maxN (Word.depth w) (Ground.maxDepth l)) N
    unfold Ground.maxN
    by_cases h : TreeN.PathLE (Word.depth w) (Ground.maxDepth l)
    · rw [ite_eq_left h]; exact ht
    · rw [ite_eq_right h]; exact hw

theorem p3ci_galerkin_potential_depth (j : Word (Child q) → QStar) :
    TreeN.PathLE (p3ciGalerkinPotential q N j).dep N := by
  change TreeN.PathLE (Ground.maxDepth (ballL q N)) N
  exact maxDepthBound q N _ (fun w hw => (Tfull_mem N w).mp hw)

theorem p3ci_galerkin_potential_solve (hq : TreeN.PathLT TreeN.zero q)
    (j : Word (Child q) → QStar) (w : Word (Child q)) (hw : InL w (Tfull q N).verts) :
    p3chRootGroundAction q N (p3ciGalerkinPotential q N j).fn w = j w := by
  have hroot : InL ([] : Word (Child q)) (Tfull q N).verts := (Tfull_mem N []).mpr (TreeN.zero_le N)
  have hagree : ∀ v, InL v (Tfull q N).verts → (p3ciGalerkinPotential q N j).fn v = p3chRootGroundSolve q N j v :=
    fun v hv => zext_on hv
  unfold p3chRootGroundAction
  rw [actS_congr (Tfull q N) _ hagree w,hagree [] hroot]
  exact p3ch_root_ground_solve q N hq j w hw

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)

def p3ciSectorNormal (w : Word (Child (TreeN.succ b))) : OmegaHaarNamedEnergyCompletion p :=
  p3boMarkedNormal p (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)

theorem p3ci_finite_normal_sum (N : TreeN) (a : FinPot (TreeN.succ b)) (hd : TreeN.PathLE a.dep N) :
    p3chFiniteNormalVector p root b a = p3bFiniteLinearSum p (Tfull (TreeN.succ b) N).verts
      (p3ciSectorNormal p root b) (fun w => TreeR.ofQ (a.fn w)) := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  unfold p3chFiniteNormalVector p3cbMovesVector p3chFiniteMoves omegaSelectedPointMoves omegaRadialCenters
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,SComplex.sumRL_mapL,SComplex.sumRL_mapL]
  calc
    _ = SComplex.sumRL (Tfull (TreeN.succ b) a.dep).verts (fun w => TreeR.ofQ (a.fn w) *
      omegaHaarCompletion_pair p Y (p3ciSectorNormal p root b w)) := by
      apply SComplex.sumRL_congr
      intro w _
      change TreeR.ofQ (p3chFiniteTarget root b a (omegaSelectedWordNode TreeN.zero root w)) *
        omegaHaarCompletion_pair p Y (p3ciSectorNormal p root b w) = _
      rw [p3ch_finite_target_word]
    _ = _ := by
      apply SComplex.sumRL_sub_carrier (Tfull (TreeN.succ b) a.dep).nodup (Tfull (TreeN.succ b) N).nodup
        (fun w hw => Tfull_nested hd hw)
      intro w _ hw
      have hz := a.vanishFrom w (TreeN.succ_le_of_lt (not_mem_Tfull_lt hw))
      rw [hz,TreeR.ofQ_zero,zero_mul]

def p3ciRationalNormalSource (d : OmegaOrientedEdge TreeN.zero → QStar)
    (w : Word (Child (TreeN.succ b))) : QStar :=
  -(d (omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
    omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w))) +
  sumL (omegaMarkedStarEdges (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)) d

theorem p3ci_rational_normal_source (X : OmegaHaarNamedEnergyCompletion p)
    (d : OmegaOrientedEdge TreeN.zero → QStar) (hd : ∀ e, r164EdgeCoord p X e = TreeR.ofQ (d e))
    (w : Word (Child (TreeN.succ b))) :
    omegaHaarCompletion_pair p X (p3ciSectorNormal p root b w) = TreeR.ofQ (p3ciRationalNormalSource root b d w) := by
  unfold p3ciSectorNormal p3ciRationalNormalSource
  rw [p3bx_marked_pair_formula,hd (omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
    omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w)),TreeR.ofQ_add,TreeR.ofQ_neg]
  apply congrArg (fun z => -(TreeR.ofQ (d (omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
    omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w)))) + z)
  rw [← SComplex.sumRL_ofQ]
  exact SComplex.sumRL_congr _ (fun e _ => hd e)

variable (N : TreeN)

def p3ciGalerkinVector (j : Word (Child (TreeN.succ b)) → QStar) : OmegaHaarNamedEnergyCompletion p :=
  p3chFiniteNormalVector p root b (p3ciGalerkinPotential (TreeN.succ b) N j)

theorem p3ci_galerkin_pair (j : Word (Child (TreeN.succ b)) → QStar) (w : Word (Child (TreeN.succ b)))
    (hw : InL w (Tfull (TreeN.succ b) N).verts) :
    omegaHaarCompletion_pair p (p3ciGalerkinVector p root b N j) (p3ciSectorNormal p root b w) = TreeR.ofQ (j w) := by
  unfold p3ciGalerkinVector p3ciSectorNormal
  rw [p3ci_normal_ground_action b N _ p root w hw (p3ci_galerkin_potential_vanish _ _ j),
    p3ci_galerkin_potential_solve _ _ (TreeN.zero_lt_succ b) j w hw]

theorem p3ci_galerkin_vector_sum (j : Word (Child (TreeN.succ b)) → QStar) :
    p3ciGalerkinVector p root b N j = p3bFiniteLinearSum p (Tfull (TreeN.succ b) N).verts
      (p3ciSectorNormal p root b) (fun w => TreeR.ofQ ((p3ciGalerkinPotential (TreeN.succ b) N j).fn w)) :=
  p3ci_finite_normal_sum p root b N _ (p3ci_galerkin_potential_depth _ _ j)

theorem p3ci_galerkin_equation (j : Word (Child (TreeN.succ b)) → QStar) (X : OmegaHaarNamedEnergyCompletion p)
    (hj : ∀ w, InL w (Tfull (TreeN.succ b) N).verts →
      omegaHaarCompletion_pair p X (p3ciSectorNormal p root b w) = TreeR.ofQ (j w)) :
    p3buNormalEquation p (Tfull (TreeN.succ b) N).verts (p3ciSectorNormal p root b)
      (fun w => TreeR.ofQ ((p3ciGalerkinPotential (TreeN.succ b) N j).fn w)) X := by
  intro w hw
  rw [← p3b_finite_linear_sum_pair,← p3ci_galerkin_vector_sum p root b N j,
    omegaHaarCompletion_pair_comm p (p3ciSectorNormal p root b w),p3ci_galerkin_pair p root b N j w hw,
    ← hj w hw,omegaHaarCompletion_pair_comm p X]

theorem p3ci_galerkin_moves_equation (ms : List OmegaCoMovingMove) :
    p3buNormalEquation p (Tfull (TreeN.succ b) N).verts (p3ciSectorNormal p root b)
      (fun w => TreeR.ofQ ((p3ciGalerkinPotential (TreeN.succ b) N
        (p3ciRationalNormalSource root b (omegaEdgeDrop TreeN.zero (omegaFiniteCoMovingPotential ms)))).fn w))
      (p3cbMovesVector p ms) := by
  apply p3ci_galerkin_equation p root b N
  intro w _
  exact p3ci_rational_normal_source p root b (p3cbMovesVector p ms) _ (p3cb_moves_vector_coordinate p ms) w

theorem p3ci_galerkin_residual_span (j : Word (Child (TreeN.succ b)) → QStar) (X : OmegaHaarNamedEnergyCompletion p)
    (hj : ∀ w, InL w (Tfull (TreeN.succ b) N).verts →
      omegaHaarCompletion_pair p X (p3ciSectorNormal p root b w) = TreeR.ofQ (j w))
    (t : Word (Child (TreeN.succ b)) → TreeR QStar) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p X (p3ciGalerkinVector p root b N j))
      (p3bFiniteLinearSum p (Tfull (TreeN.succ b) N).verts (p3ciSectorNormal p root b) t) = 𝟘 := by
  rw [p3ci_galerkin_vector_sum]
  exact p3bu_normal_residual_span p _ _ _ t X (p3ci_galerkin_equation p root b N j X hj)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ciGalerkinPotential
#print axioms LocalStar.Rootless.p3ci_galerkin_potential_vanish
#print axioms LocalStar.Rootless.p3ci_galerkin_potential_depth
#print axioms LocalStar.Rootless.p3ci_galerkin_potential_solve
#print axioms LocalStar.Rootless.p3ciSectorNormal
#print axioms LocalStar.Rootless.p3ci_finite_normal_sum
#print axioms LocalStar.Rootless.p3ciRationalNormalSource
#print axioms LocalStar.Rootless.p3ci_rational_normal_source
#print axioms LocalStar.Rootless.p3ciGalerkinVector
#print axioms LocalStar.Rootless.p3ci_galerkin_pair
#print axioms LocalStar.Rootless.p3ci_galerkin_vector_sum
#print axioms LocalStar.Rootless.p3ci_galerkin_equation
#print axioms LocalStar.Rootless.p3ci_galerkin_moves_equation
#print axioms LocalStar.Rootless.p3ci_galerkin_residual_span
