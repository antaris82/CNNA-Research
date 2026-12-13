import Phase3_0085.GalerkinWitness
import Phase3_0002.Approximation
import Phase3_0081.BestApproximation
import Phase3_0083.SectorSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b N : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "B" => FTree.verts (Tfull (TreeN.succ b) N)
local notation "normal" => p3ciSectorNormal p root b
local notation "S" => p3bFiniteLinearSum p B normal

def p3cjDualCoefficient (i w : Word (Child (TreeN.succ b))) : TreeR QStar :=
  TreeR.ofQ ((p3ciGalerkinPotential (TreeN.succ b) N (pt i)).fn w)

theorem p3cj_dual_row (i w : Word (Child (TreeN.succ b))) (hw : InL w B) :
    SComplex.sumRL B (fun v => p3cjDualCoefficient b N i v * E (normal w) (normal v)) = TreeR.ofQ (pt i w) := by
  rw [← p3b_finite_linear_sum_pair]
  change E (normal w) (p3bFiniteLinearSum p B normal
    (fun v => TreeR.ofQ ((p3ciGalerkinPotential (TreeN.succ b) N (pt i)).fn v))) = _
  rw [← p3ci_galerkin_vector_sum p root b N (pt i),omegaHaarCompletion_pair_comm p (normal w)]
  exact p3ci_galerkin_pair p root b N (pt i) w hw

def p3cjRealCoefficient (X : H) (w : Word (Child (TreeN.succ b))) : TreeR QStar :=
  SComplex.sumRL B (fun i => E (normal i) X * p3cjDualCoefficient b N i w)

theorem p3cj_real_normal_equation (X : H) :
    p3buNormalEquation p B normal (p3cjRealCoefficient p root b N X) X := by
  intro w hw
  unfold p3cjRealCoefficient
  calc
    _ = SComplex.sumRL B (fun v => SComplex.sumRL B (fun i =>
      E (normal i) X * (p3cjDualCoefficient b N i v * E (normal w) (normal v)))) := by
      apply SComplex.sumRL_congr
      intro v _
      rw [mul_comm _ (E (normal w) (normal v)),← SComplex.sumRL_mul_left]
      apply SComplex.sumRL_congr
      intro i _
      rw [mul_left_comm (E (normal w) (normal v)) (E (normal i) X),mul_comm (E (normal w) (normal v)) (p3cjDualCoefficient b N i v)]
    _ = SComplex.sumRL B (fun i => SComplex.sumRL B (fun v =>
      E (normal i) X * (p3cjDualCoefficient b N i v * E (normal w) (normal v)))) :=
        SComplex.sumRL_swap _ B B
    _ = SComplex.sumRL B (fun i => TreeR.ofQ (pt w i) * E (normal i) X) := by
      apply SComplex.sumRL_congr
      intro i _
      rw [SComplex.sumRL_mul_left,p3cj_dual_row p root b N i w hw,pt_comm i w,mul_comm]
    _ = _ := SComplex.sumRL_pt_mem (Tfull (TreeN.succ b) N).nodup hw (fun i => E (normal i) X)

def p3cjRealProject (X : H) : H := S (p3cjRealCoefficient p root b N X)

local notation "P" => p3cjRealProject p root b N

theorem p3cj_real_project_row (X : H) (w : Word (Child (TreeN.succ b))) (hw : InL w B) :
    E (normal w) (P X) = E (normal w) X := by
  unfold p3cjRealProject
  rw [p3b_finite_linear_sum_pair]
  exact p3cj_real_normal_equation p root b N X w hw

theorem p3cj_real_project_residual (X : H) (t : Word (Child (TreeN.succ b)) → TreeR QStar) :
    E (D X (P X)) (S t) = 𝟘 :=
  p3bu_normal_residual_span p B normal _ t X (p3cj_real_normal_equation p root b N X)

theorem p3cj_real_project_fixed_span (t : Word (Child (TreeN.succ b)) → TreeR QStar) : P (S t) = S t := by
  apply p3bu_normal_solution_unique p B normal _ t (S t)
  · exact p3cj_real_normal_equation p root b N (S t)
  · intro w _
    exact (p3b_finite_linear_sum_pair p B normal t (normal w)).symm

theorem p3cj_real_project_idem (X : H) : P (P X) = P X :=
  p3cj_real_project_fixed_span p root b N _

theorem p3cj_real_project_selfAdjoint : R165SelfAdjoint p P := by
  intro X Y
  have h1 := p3cj_real_project_residual p root b N X (p3cjRealCoefficient p root b N Y)
  have h2 := p3cj_real_project_residual p root b N Y (p3cjRealCoefficient p root b N X)
  change E (D X (P X)) (P Y) = 𝟘 at h1
  change E (D Y (P Y)) (P X) = 𝟘 at h2
  rw [omegaHaarCompletion_pair_difference_left] at h1 h2
  calc
    E (P X) Y = E Y (P X) := omegaHaarCompletion_pair_comm p _ _
    _ = E (P Y) (P X) := CRing.eq_of_add_neg_eq_zero h2
    _ = E (P X) (P Y) := omegaHaarCompletion_pair_comm p _ _
    _ = E X (P Y) := (CRing.eq_of_add_neg_eq_zero h1).symm

theorem p3cj_real_project_contraction (X : H) : omegaHaarCompletion_energy p (P X) ≤ omegaHaarCompletion_energy p X :=
  p3b_projection_contraction p P (p3cj_real_project_selfAdjoint p root b N) (p3cj_real_project_idem p root b N) X

theorem p3cj_real_project_rational (j : Word (Child (TreeN.succ b)) → QStar) (X : H)
    (hj : ∀ w, InL w B → E X (normal w) = TreeR.ofQ (j w)) : P X = p3ciGalerkinVector p root b N j := by
  rw [p3ci_galerkin_vector_sum]
  exact p3bu_normal_solution_unique p B normal _ _ X (p3cj_real_normal_equation p root b N X)
    (p3ci_galerkin_equation p root b N j X hj)

theorem p3cj_real_project_best (X : H) (t : Word (Child (TreeN.succ b)) → TreeR QStar) :
    E (D X (P X)) (D X (P X)) ≤ E (D X (S t)) (D X (S t)) := by
  apply p3ce_best_minimum p X (P X) (S t)
  rw [omegaHaarCompletion_pair_difference_right]
  change E (D X (P X)) (S (p3cjRealCoefficient p root b N X)) + -E (D X (P X)) (S t) = 𝟘
  rw [p3cj_real_project_residual,p3cj_real_project_residual,neg_zero,add_zero]


theorem p3cj_real_project_stability (X Y : H) : r73HaarSqDist p (P X) (P Y) ≤ r73HaarSqDist p X Y := by
  unfold r73HaarSqDist
  rw [← r165SelfAdjoint_difference p P (p3cj_real_project_selfAdjoint p root b N) X Y]
  exact p3cj_real_project_contraction p root b N (D X Y)

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "normal" => p3ciSectorNormal p root b
local notation "cs" => omegaSelectedChildIndices b
local notation "P" => p3cjRealProject p root b

private theorem moveCover (ms : List OmegaCoMovingMove)
    (hm : ∀ m, InL m ms → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) :
    ∃ M : TreeN, ∀ m, InL m ms → ∃ w : Word (Child (TreeN.succ b)),
      InL w (Tfull (TreeN.succ b) M).verts ∧ omegaSelectedWordNode TreeN.zero root w = m.vertex := by
  induction ms with
  | nil => exact ⟨TreeN.zero,fun _ h => h.elim⟩
  | cons m ms ih =>
    obtain ⟨w,hw⟩ := omegaRegularSectorNode_selected_image root b m.vertex (hm m (Or.inl rfl)).1
    obtain ⟨M,hM⟩ := ih (fun v hv => hm v (Or.inr hv))
    refine ⟨TreeN.maxN (Word.depth w) M,?_⟩
    intro v hv
    cases hv with
    | inl he =>
      subst v
      exact ⟨w,(Tfull_mem _ w).mpr (TreeN.le_maxN_left _ _),hw⟩
    | inr ht =>
      obtain ⟨u,hu,he⟩ := hM v ht
      exact ⟨u,Tfull_nested (TreeN.le_maxN_right _ _) hu,he⟩

theorem p3cj_real_project_move_bound (ms : List OmegaCoMovingMove)
    (hm : ∀ m, InL m ms → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) :
    ∃ M : TreeN, ∀ N, TreeN.PathLE M N → ∀ X : H,
      r73HaarSqDist p X (P N X) ≤ r73HaarSqDist p X (p3cbMovesVector p ms) := by
  obtain ⟨M,hM⟩ := moveCover root b ms hm
  refine ⟨M,?_⟩
  intro N hn X
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  apply p3ce_best_minimum p X (P N X) (p3cbMovesVector p ms)
  rw [omegaHaarCompletion_pair_difference_right]
  have hp : E (D X (P N X)) (P N X) = 𝟘 :=
    p3cj_real_project_residual p root b N X (p3cjRealCoefficient p root b N X)
  rw [hp]
  have hz : E (D X (P N X)) (p3cbMovesVector p ms) = 𝟘 := by
    unfold p3cbMovesVector
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_eq_zero
    intro m hi
    obtain ⟨w,hw,he⟩ := hM m hi
    have hwN := Tfull_nested hn hw
    rw [(hm m hi).2,← he]
    change TreeR.ofQ m.amount * E (D X (P N X)) (normal w) = 𝟘
    rw [omegaHaarCompletion_pair_comm p (D X (P N X)) (normal w),omegaHaarCompletion_pair_difference_right,
      p3cj_real_project_row p root b N X w hwN,add_neg_cancel,mul_zero]
  rw [hz,neg_zero,add_zero]

theorem p3cj_real_project_converges_on_closure (X : H) (hX : P3ccSectorClosure p root cs X) :
    OmegaHaarCompletionConverges p (fun n => P n X) X := by
  obtain ⟨ms,hm,hl⟩ := hX
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  obtain ⟨J,hJ⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hl k
  obtain ⟨M,hM⟩ := p3cj_real_project_move_bound p root b (ms J) (hm J)
  exact ⟨M,fun n hn => TreeR.le_trans (hM n hn X) (hJ J (TreeN.le_refl J))⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cjDualCoefficient
#print axioms LocalStar.Rootless.p3cj_dual_row
#print axioms LocalStar.Rootless.p3cjRealCoefficient
#print axioms LocalStar.Rootless.p3cj_real_normal_equation
#print axioms LocalStar.Rootless.p3cjRealProject
#print axioms LocalStar.Rootless.p3cj_real_project_row
#print axioms LocalStar.Rootless.p3cj_real_project_residual
#print axioms LocalStar.Rootless.p3cj_real_project_fixed_span
#print axioms LocalStar.Rootless.p3cj_real_project_idem
#print axioms LocalStar.Rootless.p3cj_real_project_selfAdjoint
#print axioms LocalStar.Rootless.p3cj_real_project_contraction
#print axioms LocalStar.Rootless.p3cj_real_project_rational
#print axioms LocalStar.Rootless.p3cj_real_project_best
#print axioms LocalStar.Rootless.p3cj_real_project_stability
#print axioms LocalStar.Rootless.p3cj_real_project_move_bound
#print axioms LocalStar.Rootless.p3cj_real_project_converges_on_closure
