import Rootless_Global.G615HaarPolarFrameTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r169MarkedThreePolar (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) :=
  let w := omegaStep TreeN.zero v c
  let x := omegaStep TreeN.zero w d
  let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
  let C := r165ShellMode p w d ds
  let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
  let Y := r168Residual p (r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))) C (𝟙 + -r164MarkedShellReciprocal es)
  r169FrameTransport p B X C Y (r168MarkedWeightInverse ds) (r168MarkedResidualInverse ds cs) k U

theorem r169MarkedThreePolar_pair (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hk : (k*k)*(((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es)))) =
      (𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds))))
    (x y i j : TreeR QStar) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    omegaHaarCompletion_pair p
      (r169MarkedThreePolar p v c d cs ds es k (r169Frame p B X x y))
      (r169MarkedThreePolar p v c d cs ds es k (r169Frame p B X i j)) =
      omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X i j) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨hC,ho',hY⟩ := r168Marked_diagonal_target p (omegaStep TreeN.zero v c) d ds es hd he hm
  have hi := r168MarkedResidualInverse_spec ds cs hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  unfold r169MarkedThreePolar
  exact r169FrameTransport_pair p _ _ _ _ _ _ _ _ _ k hB hX hC hY ho ho' (r168MarkedWeightInverse_spec ds hmid) hi hk x y i j

theorem r169MarkedThreePolar_factor (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN) (k g : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hg : k*g = r168MarkedResidualInverse ds es * (-(((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs)*
      (r164MarkedShellReciprocal ds*(𝟙 + -r164MarkedShellReciprocal es))))) (x y : TreeR QStar) :
    let w := omegaStep TreeN.zero v c
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    r168MarkedTargetProjection p w d ds es (r169Frame p B X x y) =
      r169MarkedThreePolar p v c d cs ds es k
        (r169Frame p B X ((r168MarkedWeightInverse ds*r164MarkedShellReciprocal ds)*x) (g*y)) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨hBC,hBY,hXC,hXY⟩ := r168Marked_diagonal_cross p v c d cs ds es hc hd he hv hm
  have hi := r168MarkedResidualInverse_spec ds cs hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  unfold r168MarkedTargetProjection r169MarkedThreePolar
  exact r169FramePolar_factorization p _ _ _ _ _ _ _ _ _ _ _ _ k g hB hX ho hBC hBY hXC hXY
    (r168MarkedWeightInverse_spec ds hmid) hi hg x y

end Rootless
end LocalStar
