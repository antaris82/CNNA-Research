import Rootless_Global.G634HaarReversiblePlaneMaps

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

structure r173Marking (c : TreeN) where
  left : List TreeN
  right : List TreeN
  left_nodup : NodupL left
  right_nodup : NodupL right
  marked : InL c left
  left_pos : TreeN.PathLT TreeN.zero (countL left)
  right_pos : TreeN.PathLT TreeN.zero (countL right)

def r173MarkingA (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) :=
  r165ShellMode p v c M.left

def r173MarkingB (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) :=
  r164MarkedShellProjector p (omegaStep TreeN.zero v c) M.right (r163EdgeUnit p (v,c))

abbrev r173MarkingIso (p v : OmegaNode TreeN.zero) (c : TreeN) (M N : r173Marking c) :=
  r173PlaneIso p (r173MarkingA p v c M) (r173MarkingB p v c M) (r173MarkingA p v c N) (r173MarkingB p v c N)

def r173MarkingMember (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) (U : OmegaHaarNamedEnergyCompletion p) : Prop :=
  r171FrameMember p (r173MarkingA p v c M) (r173MarkingB p v c M) U

theorem r173MarkingA_mem (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) :
    r173MarkingMember p v c M (r173MarkingA p v c M) :=
  ⟨𝟙,𝟘,(r169Frame_first p _ _).symm⟩

theorem r173MarkedLeft_reversible (p v : OmegaNode TreeN.zero) (c : TreeN)
    (cs ds es : List TreeN) (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j cs → InL j es) (hne : countL cs ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) :
    let M : r173Marking c := ⟨cs,ds,hc,hd,hv,ha,hm⟩
    let N : r173Marking c := ⟨es,ds,he,hd,hsub c hv,hb,hm⟩
    ∃ T : r173MarkingIso p v c M N, r172LeftOriented p v c cs ds es T.forward := by
  dsimp only
  obtain ⟨k,hp,hs⟩ := r172MarkedNormalizer_exists ds cs es ha hb
  obtain ⟨l,hq,ht⟩ := r172MarkedNormalizer_exists ds es cs hb ha
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd (hsub c hv)
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es),
    mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hs ht
  have hi := r168MarkedResidualInverse_spec ds cs ha
  have hj := r168MarkedResidualInverse_spec ds es hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es)] at hj
  have hr := r173PositiveNormer_reciprocal _ _ k l (r171MarkedResidual_ne_zero ds cs ha) hp hq hs ht
  let I := r173CommonFrameIso p _ _ _ _ _ _ _ _ _ k l hB hu hw hX hY (r168MarkedWeightInverse_spec ds hm) hi hj hs ht hr
  let J := r173PlaneIso_reframe p _ _ _ _ _ _ _ _ I
    (fun U => r173FrameMember_residual p (r165ShellMode p v c cs)
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) U (𝟙 + -r164MarkedShellReciprocal cs))
    (fun U => r173FrameMember_residual p (r165ShellMode p v c es)
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) U (𝟙 + -r164MarkedShellReciprocal es))
  refine ⟨J,?_⟩
  change r172LeftOriented p v c cs ds es (r169LeftChange p v c cs ds es k)
  unfold r172LeftOriented
  dsimp only
  apply (r171IntersectionIsometry_iff p _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) hp hs hB hu hw hX hY
    (r171MarkedLeft_intersection p v c cs ds es hc hd he hv hsub hne ha hm hb) _).mpr
  apply (r171FrameTransport_characterization p _ _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) hp hs hB hu hw hX hY (r168MarkedWeightInverse_spec ds hm) hi _).mpr
  intro x y
  rfl

theorem r173MarkedRight_reversible (p v : OmegaNode TreeN.zero) (c : TreeN)
    (cs ds es : List TreeN) (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j ds → InL j es) (hne : countL ds ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) :
    let M : r173Marking c := ⟨cs,ds,hc,hd,hv,ha,hm⟩
    let N : r173Marking c := ⟨cs,es,hc,he,hv,ha,hb⟩
    ∃ T : r173MarkingIso p v c M N, r172RightOriented p v c cs ds es T.forward := by
  dsimp only
  obtain ⟨k,hp,hs⟩ := r172MarkedNormalizer_exists cs ds es hm hb
  obtain ⟨l,hq,ht⟩ := r172MarkedNormalizer_exists cs es ds hb hm
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  have hu0 := r171MarkedResidual_ne_zero cs ds hm
  have hv0 := r171MarkedResidual_ne_zero cs es hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hu0
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal cs)] at hv0
  have hr := r173PositiveNormer_reciprocal _ _ k l hu0 hp hq hs ht
  let I := r173CommonFrameIso p _ _ _ _ _ _ _ _ _ k l hA hu hw hX hY
    (r168MarkedWeightInverse_spec cs ha) (r168MarkedResidualInverse_spec cs ds hm)
    (r168MarkedResidualInverse_spec cs es hb) hs ht hr
  let A := r165ShellMode p v c cs
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let D := r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))
  let J := r173PlaneIso_reframe p _ _ _ _ A B A D I
    (fun U => (r173FrameMember_swap p A B U).trans (r173FrameMember_residual p B A U (𝟙 + -r164MarkedShellReciprocal ds)))
    (fun U => (r173FrameMember_swap p A D U).trans (r173FrameMember_residual p D A U (𝟙 + -r164MarkedShellReciprocal es)))
  refine ⟨J,?_⟩
  change r172RightOriented p v c cs ds es (r169RightChange p v c cs ds es k)
  unfold r172RightOriented
  dsimp only
  apply (r171IntersectionIsometry_iff p _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha) hv0 hp hs hA hu hw hX hY
    (r171MarkedRight_intersection p v c cs ds es hc hd he hv hsub hne ha hm hb) _).mpr
  apply (r171FrameTransport_characterization p _ _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha) hv0 hp hs hA hu hw hX hY
    (r168MarkedWeightInverse_spec cs ha) (r168MarkedResidualInverse_spec cs ds hm) _).mpr
  intro x y
  rfl

end Rootless
end LocalStar
