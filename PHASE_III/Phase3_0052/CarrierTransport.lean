import Phase3_0051.ProjectionRealization
import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "D" => omegaHaarCompletion_difference o

theorem p3bb_support_mono (F G : List (OmegaOrientedEdge TreeN.zero)) (X : H)
    (hF : r178FiniteSupported o F X) (h : ∀ e, InL e F → InL e G) : r178FiniteSupported o G X := by
  intro e he
  exact hF e (fun hf => he (h e hf))

theorem p3bb_frame_support (F : List (OmegaOrientedEdge TreeN.zero)) (A B : H)
    (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B) (s t : TreeR QStar) :
    r178FiniteSupported o F (r169Frame o A B s t) := by
  intro e he
  have h1 : E A (r163EdgeUnit o e) = 𝟘 := ha e he
  have h2 : E B (r163EdgeUnit o e) = 𝟘 := hb e he
  unfold r164EdgeCoord
  rw [r169Frame_pair_left,h1,h2,mul_zero,mul_zero,add_zero]

theorem p3bb_marked_projector_support (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs) (X : H) :
    r178FiniteSupported o (r164MarkedShellEdges v cs) (r164MarkedShellProjector o v cs X) := by
  intro e he
  exact r164ShellProjection_coord_out o _ (r164MarkedShell_nodup v cs hc) _ _ X e he

theorem p3bb_marking_member_support (v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) (X : H)
    (hX : r173MarkingMember o v c M X) :
    r178FiniteSupported o (appL (r164MarkedShellEdges v M.left) (r164MarkedShellEdges (omegaStep TreeN.zero v c) M.right)) X := by
  obtain ⟨s,t,rfl⟩ := hX
  apply p3bb_frame_support
  · apply p3bb_support_mono o _ _ _ (p3bb_marked_projector_support o v M.left M.left_nodup _)
    intro e he
    exact inL_appL_left _ he
  · apply p3bb_support_mono o _ _ _ (p3bb_marked_projector_support o (omegaStep TreeN.zero v c) M.right M.right_nodup _)
    intro e he
    exact inL_appL_right _ he

theorem p3bb_ambient_rotation_difference_support (F : List (OmegaOrientedEdge TreeN.zero)) (A B X : H)
    (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B) (q : r173RotationCoord) :
    r178FiniteSupported o F (D (r174AmbientRotation o A B q X) X) := by
  intro e he
  have hz : ∀ s t : TreeR QStar, E (r169Frame o A B s t) (r163EdgeUnit o e) = 𝟘 :=
    fun s t => p3bb_frame_support o F A B ha hb s t e he
  unfold r164EdgeCoord r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,
    hz,hz,neg_zero,add_zero,add_zero,add_neg_cancel]

end

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "D" => omegaHaarCompletion_difference o
local notation "E" => omegaHaarCompletion_pair o

theorem p3bb_marking_intersection_zero (v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) (X : H)
    (hm : r173MarkingMember o v c M X) (hr : p3hRealized o b x ρ X) : X = omegaHaarCompletion_zero o :=
  p3ba_finite_image_zero o b x ρ X _ (p3bb_marking_member_support o v c M X hm) hr

theorem p3bb_realized_difference_finite_zero (F : List (OmegaOrientedEdge TreeN.zero)) (A B : V)
    (hf : r178FiniteSupported o F (D (R A) (R B))) : R A = R B := by
  have hr : R (p3hPairAdd o b x ρ A (p3hPairNeg o b x ρ B)) = D (R A) (R B) := by
    rw [p3h_pair_realize_add,p3h_pair_realize_neg]
    <;> rfl
  have hs : r178FiniteSupported o F (R (p3hPairAdd o b x ρ A (p3hPairNeg o b x ρ B))) := by
    rw [hr]
    exact hf
  have hz := p3ba_realized_finite_zero o b x ρ F _ hs
  rw [hr] at hz
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mp hz

theorem p3bb_ambient_rotation_realized_iff_fixed (F : List (OmegaOrientedEdge TreeN.zero)) (A B : H)
    (ha : r178FiniteSupported o F A) (hb : r178FiniteSupported o F B) (q : r173RotationCoord) (X : V) :
    p3hRealized o b x ρ (r174AmbientRotation o A B q (R X)) ↔ r174AmbientRotation o A B q (R X) = R X := by
  constructor
  · intro h
    obtain ⟨Y,hY⟩ := (p3h_pair_realize_image o b x ρ _).mpr h
    rw [← hY]
    apply p3bb_realized_difference_finite_zero o b x ρ F Y X
    rw [hY]
    exact p3bb_ambient_rotation_difference_support o F A B (R X) ha hb q
  · intro h
    rw [h]
    exact (p3h_pair_realize_image o b x ρ _).mp ⟨X,rfl⟩

theorem p3bb_projection_energy_split (X : H) (A : V) (h : ∀ i,
    E (p3fUnitIncrement o b (x::ρ) i) (R A) = E (p3fUnitIncrement o b (x::ρ) i) X) :
    E X X = E (R A) (R A) + E (D X (R A)) (D X (R A)) :=
  p3j_component_pythagoras o b x ρ X A h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bb_support_mono
#print axioms LocalStar.Rootless.p3bb_frame_support
#print axioms LocalStar.Rootless.p3bb_marked_projector_support
#print axioms LocalStar.Rootless.p3bb_marking_member_support
#print axioms LocalStar.Rootless.p3bb_ambient_rotation_difference_support
#print axioms LocalStar.Rootless.p3bb_marking_intersection_zero
#print axioms LocalStar.Rootless.p3bb_realized_difference_finite_zero
#print axioms LocalStar.Rootless.p3bb_ambient_rotation_realized_iff_fixed

#print axioms LocalStar.Rootless.p3bb_projection_energy_split
