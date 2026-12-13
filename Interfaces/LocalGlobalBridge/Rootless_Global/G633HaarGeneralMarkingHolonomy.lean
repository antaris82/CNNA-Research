import Rootless_Global.G631HaarMarkedRectangleObstruction
import Rootless_Global.G632HaarPositiveRationalSquareRoot

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r172MarkedNormalizer_exists (fixed old new : List TreeN)
    (ho : TreeN.PathLT TreeN.zero (countL old)) (hn : TreeN.PathLT TreeN.zero (countL new)) :
    ∃ k : TreeR QStar, 𝟘 < k ∧
      (k*k)*(((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal new)*
        (𝟙 + -((𝟙 + -r164MarkedShellReciprocal fixed)*(𝟙 + -r164MarkedShellReciprocal new)))) =
        (𝟙 + -r164MarkedShellReciprocal old)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal fixed)*(𝟙 + -r164MarkedShellReciprocal old))) := by
  rw [r168MarkedResidual_real fixed new,r168MarkedResidual_real fixed old]
  exact r172PositiveQ_normalizer _ _ (r168ResidualWeightQ_pos _ _ ho) (r168ResidualWeightQ_pos _ _ hn)

def r172LeftOriented (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
  let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
  r171IntersectionIsometry p B X Y T

def r172RightOriented (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  let A := r165ShellMode p v c cs
  let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
  let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
  r171IntersectionIsometry p A X Y T

theorem r172LeftOriented_fixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : r172LeftOriented p v c cs ds es T) : r172LeftFixed p v c cs ds es T :=
  r172FixedPairIsometry_of_intersection p _ _ _ T h

theorem r172RightOriented_fixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : r172RightOriented p v c cs ds es T) : r172RightFixed p v c cs ds es T :=
  r172FixedPairIsometry_of_intersection p _ _ _ T h

theorem r172MarkedLeftOriented_exists (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j cs → InL j es) (hne : countL cs ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) :
    ∃ T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p, r172LeftOriented p v c cs ds es T := by
  obtain ⟨k,hp,hs⟩ := r172MarkedNormalizer_exists ds cs es ha hb
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd (hsub c hv)
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es),
    mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hs
  have hi := r168MarkedResidualInverse_spec ds cs ha
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  refine ⟨r169LeftChange p v c cs ds es k,?_⟩
  unfold r172LeftOriented
  dsimp only
  apply (r171IntersectionIsometry_iff p _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) hp hs hB hu hw hX hY
    (r171MarkedLeft_intersection p v c cs ds es hc hd he hv hsub hne ha hm hb) _).mpr
  apply (r171FrameTransport_characterization p _ _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) hp hs hB hu hw hX hY (r168MarkedWeightInverse_spec ds hm) hi _).mpr
  intro x y
  rfl

theorem r172MarkedRightOriented_exists (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j ds → InL j es) (hne : countL ds ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) :
    ∃ T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p, r172RightOriented p v c cs ds es T := by
  obtain ⟨k,hp,hs⟩ := r172MarkedNormalizer_exists cs ds es hm hb
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  have hv0 := r171MarkedResidual_ne_zero cs es hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal cs)] at hv0
  refine ⟨r169RightChange p v c cs ds es k,?_⟩
  unfold r172RightOriented
  dsimp only
  apply (r171IntersectionIsometry_iff p _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha) hv0 hp hs hA hu hw hX hY
    (r171MarkedRight_intersection p v c cs ds es hc hd he hv hsub hne ha hm hb) _).mpr
  apply (r171FrameTransport_characterization p _ _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha) hv0 hp hs hA hu hw hX hY
    (r168MarkedWeightInverse_spec cs ha) (r168MarkedResidualInverse_spec cs ds hm) _).mpr
  intro x y
  rfl

theorem r172MarkedRectangle_oriented_nonflat (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs)
    (hv : InL c cs) (hl : ∀ j, InL j cs → InL j es) (hr : ∀ j, InL j ds → InL j fs)
    (hleft : countL cs ≠ countL es) (hright : countL ds ≠ countL fs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hb : TreeN.PathLT TreeN.zero (countL es))
    (hm : TreeN.PathLT TreeN.zero (countL ds)) (hn : TreeN.PathLT TreeN.zero (countL fs)) :
    ∃ L R R' L' : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p,
      r172LeftOriented p v c cs ds es L ∧ r172RightOriented p v c cs ds fs R ∧
      r172RightOriented p v c es ds fs R' ∧ r172LeftOriented p v c cs fs es L' ∧
      R' (L (r165ShellMode p v c cs)) ≠ L' (R (r165ShellMode p v c cs)) := by
  obtain ⟨L,hL⟩ := r172MarkedLeftOriented_exists p v c cs ds es hc hd he hv hl hleft ha hm hb
  obtain ⟨R,hR⟩ := r172MarkedRightOriented_exists p v c cs ds fs hc hd hf hv hr hright ha hm hn
  obtain ⟨R',hR'⟩ := r172MarkedRightOriented_exists p v c es ds fs he hd hf (hl c hv) hr hright hb hm hn
  obtain ⟨L',hL'⟩ := r172MarkedLeftOriented_exists p v c cs fs es hc hf he hv hl hleft ha hn hb
  exact ⟨L,R,R',L',hL,hR,hR',hL',r172MarkedRectangle_nonflat p v c cs es ds fs hc he hd hf hv (hl c hv)
    hleft hright ha hb hm hn L R R' L' (r172LeftOriented_fixed p v c cs ds es L hL)
    (r172RightOriented_fixed p v c cs ds fs R hR) (r172RightOriented_fixed p v c es ds fs R' hR')
    (r172LeftOriented_fixed p v c cs fs es L' hL')⟩

end Rootless
end LocalStar
