import Phase3_0078.RadialProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "coord" => r164EdgeCoord p

private theorem move_coordinate (m : OmegaCoMovingMove) (f : OmegaOrientedEdge TreeN.zero) :
    TreeR.ofQ (m.amount) * coord (p3boMarkedNormal p m.vertex m.children) f =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaCoMovingPotential m.vertex m.children m.amount) f) := by
  let v := m.vertex
  let cs := m.children
  let e := (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  by_cases he : f = e
  · subst f
    rw [omegaCoMovingPotential_incoming_drop v cs m.distinct m.amount,TreeR.ofQ_neg,
      p3bo_marked_normal_coord_in p v cs m.distinct _ (Or.inl rfl)]
    change TreeR.ofQ m.amount * r164MarkedShellSign v e = _
    rw [r164MarkedShellSign,ite_eq_left rfl,mul_neg,mul_one]
  · cases hm : memB f (r164MarkedShellEdges v cs)
    · have hnot := (memB_false_iff f _).mp hm
      rw [p3bo_marked_normal_coord_out p v cs m.distinct f hnot,mul_zero]
      have hno : ¬ InL f (omegaCoMovingCenterEdges v cs) := hnot
      rw [omegaCoMovingPotential_outside_drop v cs m.amount f hno,TreeR.ofQ_zero]
    · have hin := (memB_iff f _).mp hm
      rw [p3bo_marked_normal_coord_in p v cs m.distinct f hin,r164MarkedShellSign,ite_eq_right he,mul_one]
      change f = e ∨ InL f (omegaMarkedStarEdges v cs) at hin
      cases hin with
      | inl hh => exact (he hh).elim
      | inr hh =>
        obtain ⟨a,ha,hr⟩ := inL_mapL_inv hh
        rw [hr,omegaCoMovingPotential_selected_drop v cs m.distinct m.amount a ha]

def p3cbMovesVector (ms : List OmegaCoMovingMove) : H :=
  p3bFiniteLinearSum p ms (fun m => p3boMarkedNormal p m.vertex m.children) (fun m => TreeR.ofQ m.amount)

theorem p3cb_moves_vector_coordinate (ms : List OmegaCoMovingMove) (f : OmegaOrientedEdge TreeN.zero) :
    coord (p3cbMovesVector p ms) f = TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaFiniteCoMovingPotential ms) f) := by
  induction ms with
  | nil =>
    change E (omegaHaarCompletion_zero p) (r163EdgeUnit p f) = TreeR.ofQ (omegaEdgeDrop TreeN.zero (fun _ => 𝟘) f)
    rw [omegaHaarCompletion_pair_zero_left,omegaEdgeDrop_const,TreeR.ofQ_zero]
  | cons m ms ih =>
    change E (omegaHaarCompletion_add p (omegaHaarCompletion_scale p (TreeR.ofQ m.amount)
      (p3boMarkedNormal p m.vertex m.children)) (p3cbMovesVector p ms)) (r163EdgeUnit p f) =
        TreeR.ofQ (omegaEdgeDrop TreeN.zero (fun x => omegaCoMovingPotential m.vertex m.children m.amount x + omegaFiniteCoMovingPotential ms x) f)
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaEdgeDrop_add_potentials,TreeR.ofQ_add]
    change TreeR.ofQ m.amount * coord (p3boMarkedNormal p m.vertex m.children) f + coord (p3cbMovesVector p ms) f = _
    rw [move_coordinate p m f,ih]

variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "r" => (inv (omegaNoteArity j))
local notation "P" => (omegaGeometricVariationProfile j)
local notation "V" => (fun H => omegaRadialVariation root j H P)
local notation "X" => (p3bxRadialVector p root j)
local notation "L" => (p3bzRadialLimit p root b)
local notation "e" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "C" => (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p e))
local notation "R" => (D C L)
local notation "cs" => (omegaSelectedChildIndices j)

theorem p3cb_radial_stage_moves (n : TreeN) : X n = p3cbMovesVector p (omegaRadialMoves root j n P) := by
  apply r164EdgeCoord_ext p
  intro f
  rw [p3bx_radial_vector_coordinate,p3cb_moves_vector_coordinate] <;>
    rfl

theorem p3cb_radial_residual_moves (ms : List OmegaCoMovingMove)
    (hm : ∀ m, InL m ms → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) :
    E R (p3cbMovesVector p ms) = 𝟘 := by
  unfold p3cbMovesVector
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro m hi
  rw [(hm m hi).2,p3cb_radial_residual_selected_normal p root b m.vertex (hm m hi).1,mul_zero]

theorem p3cb_radial_residual_stage (n : TreeN) : E R (X n) = 𝟘 := by
  rw [p3cb_radial_stage_moves]
  apply p3cb_radial_residual_moves
  exact omegaSelectedPointMoves_valid root _ _ _ _ (omegaRadialCenters_selected root j n)

theorem p3cb_radial_residual_limit : E R L = 𝟘 :=
  p3f_pair_zero_of_strong_limit p X L R (p3bz_radial_limit_converges p root b) (p3cb_radial_residual_stage p root b)

theorem p3cb_radial_residual_closed (Y : H) (ms : TreeN → List OmegaCoMovingMove)
    (hm : ∀ n m, InL m (ms n) → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (hY : OmegaHaarCompletionConverges p (fun n => p3cbMovesVector p (ms n)) Y) : E R Y = 𝟘 :=
  p3f_pair_zero_of_strong_limit p _ Y R hY (fun n => p3cb_radial_residual_moves p root b (ms n) (hm n))

private theorem sourceSplit (A B : H) : omegaHaarCompletion_add p (D A B) B = A := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_assoc,neg_add_cancel,add_zero]

theorem p3cb_radial_limit_energy : E L L = TreeR.ofQ r := by
  have hC : E C C = 𝟙 := by
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,r163EdgeUnit_pair_self,mul_one,neg_mul_neg,mul_one]
  have he := p3n_orthogonal_sum_energy p R L ((omegaHaarCompletion_pair_comm p L R).trans (p3cb_radial_residual_limit p root b))
  rw [sourceSplit p C L,hC,omegaHaarCompletion_pair_self p R,p3ca_radial_capacity_attained,TreeR.ofQ_add,TreeR.ofQ_one,TreeR.ofQ_neg] at he
  have h : (𝟙 : TreeR QStar) = (𝟙 + -TreeR.ofQ r) + TreeR.ofQ r := by
    rw [add_assoc,neg_add_cancel,add_zero]
  exact CRing.add_left_cancel (he.symm.trans h)

private theorem splitDifference (A B T : H) : omegaHaarCompletion_add p (D A B) (D B T) = D A T := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right p Z A B,
    omegaHaarCompletion_pair_difference_right p Z B T,omegaHaarCompletion_pair_difference_right p Z A T,
    ← add_assoc,add_assoc (E Z A),neg_add_cancel,add_zero]

theorem p3cb_radial_exact_tail (n : TreeN) : E (D L (X n)) (D L (X n)) =
    TreeR.ofQ (omegaNoteDecay j (TreeN.succ (TreeN.succ n))) := by
  let T := D L (X n)
  have ht : E R T = 𝟘 := by
    unfold T
    rw [omegaHaarCompletion_pair_difference_right,p3cb_radial_residual_limit,p3cb_radial_residual_stage,neg_zero,add_zero]
  have he := p3n_orthogonal_sum_energy p R T ((omegaHaarCompletion_pair_comm p T R).trans ht)
  rw [splitDifference p C L (X n),omegaHaarCompletion_pair_self p (D C (X n)),p3ca_radial_stage_capacity_energy,
    omegaHaarCompletion_pair_self p R,p3ca_radial_capacity_attained,TreeR.ofQ_add] at he
  exact (CRing.add_left_cancel he).symm

theorem p3cb_radial_projection_energy (Y : H) (ms : TreeN → List OmegaCoMovingMove)
    (hm : ∀ n m, InL m (ms n) → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (hY : OmegaHaarCompletionConverges p (fun n => p3cbMovesVector p (ms n)) Y) :
    E (D C Y) (D C Y) = TreeR.ofQ (𝟙 + -r) + E (D L Y) (D L Y) := by
  have hz : E R (D L Y) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,p3cb_radial_residual_limit,
      p3cb_radial_residual_closed p root b Y ms hm hY,neg_zero,add_zero]
  have he := p3n_orthogonal_sum_energy p R (D L Y) ((omegaHaarCompletion_pair_comm p (D L Y) R).trans hz)
  rw [splitDifference p C L Y,omegaHaarCompletion_pair_self p R,p3ca_radial_capacity_attained] at he
  exact he

theorem p3cb_radial_projection_unique (Y : H) (ms : TreeN → List OmegaCoMovingMove)
    (hm : ∀ n m, InL m (ms n) → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (hY : OmegaHaarCompletionConverges p (fun n => p3cbMovesVector p (ms n)) Y)
    (hE : E (D C Y) (D C Y) = TreeR.ofQ (𝟙 + -r)) : Y = L := by
  have he := p3cb_radial_projection_energy p root b Y ms hm hY
  rw [hE] at he
  have hz : E (D L Y) (D L Y) = 𝟘 := by
    exact CRing.add_left_cancel (show TreeR.ofQ (𝟙 + -r) + E (D L Y) (D L Y) = TreeR.ofQ (𝟙 + -r) + 𝟘 from by rw [add_zero]; exact he.symm)
  exact ((omegaHaarCompletion_difference_zero_iff p L Y).mp ((omegaHaarCompletion_pair_definite p (D L Y)).mp hz)).symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cbMovesVector
#print axioms LocalStar.Rootless.p3cb_moves_vector_coordinate
#print axioms LocalStar.Rootless.p3cb_radial_stage_moves
#print axioms LocalStar.Rootless.p3cb_radial_residual_moves
#print axioms LocalStar.Rootless.p3cb_radial_residual_stage
#print axioms LocalStar.Rootless.p3cb_radial_residual_limit
#print axioms LocalStar.Rootless.p3cb_radial_residual_closed
#print axioms LocalStar.Rootless.p3cb_radial_limit_energy
#print axioms LocalStar.Rootless.p3cb_radial_exact_tail
#print axioms LocalStar.Rootless.p3cb_radial_projection_energy
#print axioms LocalStar.Rootless.p3cb_radial_projection_unique
