import Rootless_Global.G626HaarIntersectionFixedTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r171MarkedLeft_characterization (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hz : InL c es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hp : 𝟘 < k)
    (hk : (k*k)*r168ResidualWeightQ (countL ds) (countL es)=r168ResidualWeightQ (countL ds) (countL cs))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
    r171FixingIsometry p B X Y T ↔ ∀ x y : TreeR QStar,
      T (r169Frame p B X x y) = r169LeftChange p v c cs ds es (TreeR.ofQ k) (r169Frame p B X x y) := by
  dsimp only
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd hz
  have hs := r170MarkedResidual_scale ds cs es k hk
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es),
    mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hs
  have hi := r168MarkedResidualInverse_spec ds cs ha
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  unfold r169LeftChange r169KeepTransport
  exact r171FrameTransport_characterization p _ _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) (TreeR.ofQ_lt_ofQ hp) hs hB hu hw hX hY
    (r168MarkedWeightInverse_spec ds hm) hi T

theorem r171MarkedRight_characterization (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hp : 𝟘 < k)
    (hk : (k*k)*r168ResidualWeightQ (countL cs) (countL es)=r168ResidualWeightQ (countL cs) (countL ds))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) :
    let A := r165ShellMode p v c cs
    let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
    r171FixingIsometry p A X Y T ↔ ∀ x y : TreeR QStar,
      T (r169Frame p A X x y) = r169RightChange p v c cs ds es (TreeR.ofQ k) (r169Frame p A X x y) := by
  dsimp only
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  have hs := r170MarkedResidual_scale cs ds es k hk
  have hv0 := r171MarkedResidual_ne_zero cs es hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal cs)] at hv0
  unfold r169RightChange r169KeepTransport
  exact r171FrameTransport_characterization p _ _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha)
    hv0 (TreeR.ofQ_lt_ofQ hp) hs hA hu hw hX hY
    (r168MarkedWeightInverse_spec cs ha) (r168MarkedResidualInverse_spec cs ds hm) T

theorem r171MarkedLeft_intersection_characterization (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j cs → InL j es) (hne : countL cs ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hp : 𝟘 < k)
    (hk : (k*k)*r168ResidualWeightQ (countL ds) (countL es)=r168ResidualWeightQ (countL ds) (countL cs))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
    r171IntersectionIsometry p B X Y T ↔ ∀ x y : TreeR QStar,
      T (r169Frame p B X x y) = r169LeftChange p v c cs ds es (TreeR.ofQ k) (r169Frame p B X x y) := by
  dsimp only
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd (hsub c hv)
  have hs := r170MarkedResidual_scale ds cs es k hk
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es),
    mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hs
  exact (r171IntersectionIsometry_iff p _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) (TreeR.ofQ_lt_ofQ hp) hs hB hu hw hX hY
    (r171MarkedLeft_intersection p v c cs ds es hc hd he hv hsub hne ha hm hb) T).trans
    (r171MarkedLeft_characterization p v c cs ds es k hc hd he hv (hsub c hv) ha hm hb hp hk T)

theorem r171MarkedRight_intersection_characterization (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hsub : ∀ j, InL j ds → InL j es) (hne : countL ds ≠ countL es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hp : 𝟘 < k)
    (hk : (k*k)*r168ResidualWeightQ (countL cs) (countL es)=r168ResidualWeightQ (countL cs) (countL ds))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) :
    let A := r165ShellMode p v c cs
    let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
    r171IntersectionIsometry p A X Y T ↔ ∀ x y : TreeR QStar,
      T (r169Frame p A X x y) = r169RightChange p v c cs ds es (TreeR.ofQ k) (r169Frame p A X x y) := by
  dsimp only
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  have hs := r170MarkedResidual_scale cs ds es k hk
  have hv0 := r171MarkedResidual_ne_zero cs es hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal cs)] at hv0
  exact (r171IntersectionIsometry_iff p _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha)
    hv0 (TreeR.ofQ_lt_ofQ hp) hs hA hu hw hX hY
    (r171MarkedRight_intersection p v c cs ds es hc hd he hv hsub hne ha hm hb) T).trans
    (r171MarkedRight_characterization p v c cs ds es k hc hd he hv ha hm hb hp hk T)

end Rootless
end LocalStar
