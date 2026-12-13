import Rootless_Global.G216InfiniteChildEscape
import Rootless_Global.G656HaarMarkedHolonomyFrame

open ListOps

namespace LocalStar.Rootless

theorem run2B04_every_marking_has_moving_holonomy (p v : OmegaNode TreeN.zero)
    (c : TreeN) (M : r173Marking c) :
    ∃ H : R165Endo p, r173Holonomy p v c M H ∧
      H (r173MarkingA p v c M) ≠ r173MarkingA p v c M := by
  cases M with
  | mk cs ds hc hd hv ha hm =>
    exact r173MarkedRectangle_holonomy_exists p v c
      cs (omegaFreshChildLabel cs :: cs) ds (omegaFreshChildLabel ds :: ds)
      hc ⟨omegaFreshChildLabel_not_mem cs, hc⟩ hd ⟨omegaFreshChildLabel_not_mem ds, hd⟩
      hv (fun _ h => Or.inr h) (fun _ h => Or.inr h)
      (TreeN.ne_of_lt (TreeN.lt_succ_self (countL cs)))
      (TreeN.ne_of_lt (TreeN.lt_succ_self (countL ds)))
      ha (TreeN.zero_lt_succ (countL cs)) hm (TreeN.zero_lt_succ (countL ds))

theorem run2B04_conjugate_moves_marked_vector (p v : OmegaNode TreeN.zero)
    (c : TreeN) (M : r173Marking c) (C D : OmegaHaarNamedEnergyCompletion p)
    (G : r173PlaneIso p (r173MarkingA p v c M) (r173MarkingB p v c M) C D) :
    ∃ H : R165Endo p, r173Holonomy p v c M H ∧
      G.forward (H (G.backward (G.forward (r173MarkingA p v c M)))) ≠
        G.forward (r173MarkingA p v c M) := by
  obtain ⟨H, hH, hmove⟩ := run2B04_every_marking_has_moving_holonomy p v c M
  have hA := r173MarkingA_mem p v c M
  have hHA := r173Holonomy_member p v c M H hH _ hA
  refine ⟨H, hH, ?_⟩
  rw [G.left_inverse _ hA]
  intro heq
  exact hmove (r173PlaneIso_injective p _ _ C D G _ _ hHA hA heq)

theorem run2B04_holonomies_commute_on_members (p v : OmegaNode TreeN.zero)
    (c : TreeN) (M : r173Marking c) (H K : R165Endo p)
    (hH : r173Holonomy p v c M H) (hK : r173Holonomy p v c M K)
    (U : OmegaHaarNamedEnergyCompletion p) (hU : r173MarkingMember p v c M U) :
    H (K U) = K (H U) := by
  obtain ⟨A, B, hF, hmem, hclass⟩ := r176Marked_holonomy_rotation p v c M
  obtain ⟨q, _, hq⟩ := hclass H hH
  obtain ⟨s, _, hs⟩ := hclass K hK
  have onMember (F : R165Endo p) (r : r173RotationCoord)
      (hcoord : ∀ x y : TreeR QStar, F (r169Frame p A B x y) =
        r173RotationAction p A B r (r169Frame p A B x y))
      (V : OmegaHaarNamedEnergyCompletion p) (hV : r173MarkingMember p v c M V) :
      F V = r173RotationAction p A B r V := by
    obtain ⟨x, y, hxy⟩ := (hmem V).mpr hV
    rw [hxy]
    exact hcoord x y
  have hcomm : r173RotationAction p A B q (r173RotationAction p A B s U) =
      r173RotationAction p A B s (r173RotationAction p A B q U) := by
    obtain ⟨x, y, hxy⟩ := (hmem U).mpr hU
    rw [hxy]
    exact r173RotationAction_comm p A B q s hF x y
  calc
    H (K U) = r173RotationAction p A B q (K U) :=
      onMember H q hq (K U) (r173Holonomy_member p v c M K hK U hU)
    _ = r173RotationAction p A B q (r173RotationAction p A B s U) :=
      congrArg (r173RotationAction p A B q) (onMember K s hs U hU)
    _ = r173RotationAction p A B s (r173RotationAction p A B q U) := hcomm
    _ = r173RotationAction p A B s (H U) :=
      congrArg (r173RotationAction p A B s) (onMember H q hq U hU).symm
    _ = K (H U) :=
      (onMember K s hs (H U) (r173Holonomy_member p v c M H hH U hU)).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.run2B04_every_marking_has_moving_holonomy
#print axioms LocalStar.Rootless.run2B04_conjugate_moves_marked_vector
#print axioms LocalStar.Rootless.run2B04_holonomies_commute_on_members
