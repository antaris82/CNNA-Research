import Rootless_Global.G616HaarNestedShellFrames
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r169Frame_swap (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :
    r169Frame p A B x y = r169Frame p B A y x := by
  unfold r169Frame
  exact omegaHaarCompletion_add_comm p _ _

open PolyId

theorem r169ResidualCoord_cert :
    polyCheck (PE.var TreeN.zero*PE.var TreeN.one + PE.var (TreeN.succ TreeN.one)*
        (PE.var (TreeN.succ (TreeN.succ TreeN.one)) + -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))*PE.var TreeN.one)))
      (PE.var (TreeN.succ TreeN.one)*PE.var (TreeN.succ (TreeN.succ TreeN.one)) +
       (PE.var TreeN.zero + -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))*PE.var (TreeN.succ TreeN.one)))*PE.var TreeN.one) = true := by
  decide +kernel

theorem r169Frame_fromResidual (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (a x y : TreeR QStar) :
    r169Frame p B (r168Residual p A B a) x y = r169Frame p A B y (x + -(a*y)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [r169Frame_pair_right,r169Frame_pair_right,r168Residual_right_pair]
  exact polyCheck_sound (lookup [x,omegaHaarCompletion_pair p C B,y,omegaHaarCompletion_pair p C A,a]) r169ResidualCoord_cert

theorem r169Frame_toResidual (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (a x y : TreeR QStar) :
    r169Frame p A B x y = r169Frame p B (r168Residual p A B a) (y+a*x) x := by
  rw [r169Frame_fromResidual p A B a (y+a*x) x,add_assoc,add_neg_cancel,add_zero]

def r169KeepTransport (p : OmegaNode TreeN.zero) (A B D : OmegaHaarNamedEnergyCompletion p)
    (a z s t k : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :=
  r169FrameTransport p B (r168Residual p A B a) B (r168Residual p D B z) s t k U

theorem r169KeepTransport_coordinates (p : OmegaNode TreeN.zero) (A B D : OmegaHaarNamedEnergyCompletion p)
    (a z m u s t k : TreeR QStar) (hB : omegaHaarCompletion_pair p B B=m)
    (hX : omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p A B a)=u)
    (ho : omegaHaarCompletion_pair p (r168Residual p A B a) B=𝟘) (hs : s*m=𝟙) (ht : t*u=𝟙)
    (x y : TreeR QStar) :
    r169KeepTransport p A B D a z s t k (r169Frame p A B x y) =
      r169Frame p D B (k*x) (y+a*x + -(z*(k*x))) := by
  unfold r169KeepTransport
  rw [r169Frame_toResidual p A B a x y,r169FrameTransport_coordinates p B _ B _ m u s t k hB hX ho hs ht,
    r169Frame_fromResidual]

def r169LeftChange (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) :=
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  r169KeepTransport p (r165ShellMode p v c cs) B (r165ShellMode p v c es)
    (𝟙 + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal es)
    (r168MarkedWeightInverse ds) (r168MarkedResidualInverse ds cs) k U

def r169RightChange (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) :=
  let A := r165ShellMode p v c cs
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let D := r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))
  r169KeepTransport p B A D (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es)
    (r168MarkedWeightInverse cs) (r168MarkedResidualInverse cs ds) k U

theorem r169LeftChange_coordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds)) (x y : TreeR QStar) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    r169LeftChange p v c cs ds es k (r169Frame p (r165ShellMode p v c cs) B x y) =
      r169Frame p (r165ShellMode p v c es) B (k*x) (y+a*x + -(z*(k*x))) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  unfold r169LeftChange
  have hinv := r168MarkedResidualInverse_spec ds cs hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hinv
  exact r169KeepTransport_coordinates p _ _ _ _ _ _ _ _ _ k hB hX ho
    (r168MarkedWeightInverse_spec ds hm) hinv x y

theorem r169RightChange_coordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds)) (x y : TreeR QStar) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let D := r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    r169RightChange p v c cs ds es k (r169Frame p A B x y) = r169Frame p A D (x+a*y + -(z*(k*y))) (k*y) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  unfold r169RightChange
  rw [r169Frame_swap p (r165ShellMode p v c cs) _ x y,
    r169KeepTransport_coordinates p _ _ _ _ _ _ _ _ _ k hB hX ho (r168MarkedWeightInverse_spec cs hb)
      (r168MarkedResidualInverse_spec cs ds hm),r169Frame_swap]
theorem r169KeepTransport_pair (p : OmegaNode TreeN.zero) (A B D : OmegaHaarNamedEnergyCompletion p)
    (a z m u v s t k : TreeR QStar) (hB : omegaHaarCompletion_pair p B B=m)
    (hX : omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p A B a)=u)
    (hY : omegaHaarCompletion_pair p (r168Residual p D B z) (r168Residual p D B z)=v)
    (ho : omegaHaarCompletion_pair p (r168Residual p A B a) B=𝟘)
    (ho' : omegaHaarCompletion_pair p (r168Residual p D B z) B=𝟘)
    (hs : s*m=𝟙) (ht : t*u=𝟙) (hk : (k*k)*v=u) (x y i j : TreeR QStar) :
    omegaHaarCompletion_pair p
      (r169KeepTransport p A B D a z s t k (r169Frame p A B x y))
      (r169KeepTransport p A B D a z s t k (r169Frame p A B i j)) =
      omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B i j) := by
  rw [r169Frame_toResidual p A B a x y,r169Frame_toResidual p A B a i j]
  unfold r169KeepTransport
  exact r169FrameTransport_pair p B _ B _ m u v s t k hB hX hB hY ho ho' hs ht hk _ _ _ _

theorem r169LeftChange_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hz : InL c es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hk : (k*k)*(((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal ds)))) =
      (𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds))))
    (x y i j : TreeR QStar) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    omegaHaarCompletion_pair p
      (r169LeftChange p v c cs ds es k (r169Frame p (r165ShellMode p v c cs) B x y))
      (r169LeftChange p v c cs ds es k (r169Frame p (r165ShellMode p v c cs) B i j)) =
      omegaHaarCompletion_pair p (r169Frame p (r165ShellMode p v c cs) B x y) (r169Frame p (r165ShellMode p v c cs) B i j) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,ho',hY⟩ := r168Marked_diagonal_source p v c es ds he hd hz
  have hi := r168MarkedResidualInverse_spec ds cs hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  unfold r169LeftChange
  exact r169KeepTransport_pair p _ _ _ _ _ _ _ _ _ _ k hB hX hY ho ho' (r168MarkedWeightInverse_spec ds hm) hi hk x y i j

theorem r169RightChange_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hk : (k*k)*(((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal es)))) =
      (𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds))))
    (x y i j : TreeR QStar) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    omegaHaarCompletion_pair p (r169RightChange p v c cs ds es k (r169Frame p A B x y))
      (r169RightChange p v c cs ds es k (r169Frame p A B i j)) =
      omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B i j) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,ho',hY⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  rw [r169Frame_swap p (r165ShellMode p v c cs) _ x y,r169Frame_swap p (r165ShellMode p v c cs) _ i j]
  unfold r169RightChange
  exact r169KeepTransport_pair p _ _ _ _ _ _ _ _ _ _ k hB hX hY ho ho' (r168MarkedWeightInverse_spec cs hb)
    (r168MarkedResidualInverse_spec cs ds hm) hk y x j i
theorem r169LeftChange_projectionFactor (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k g : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hsub : ∀ i, InL i cs → InL i es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hg : k*g = r168MarkedResidualInverse ds es * (((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) +
      -((𝟙 + -r164MarkedShellReciprocal cs)*((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal ds)))))
    (x y : TreeR QStar) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
    r168DiagonalProjection p B Y (r168MarkedWeightInverse ds) (r168MarkedResidualInverse ds es) (r169Frame p B X x y) =
      r169LeftChange p v c cs ds es k (r169Frame p B X x (g*y)) := by
  dsimp only
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,ho',_⟩ := r168Marked_diagonal_source p v c es ds he hd (hsub c hv)
  have hi := r168MarkedResidualInverse_spec ds cs hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hi
  unfold r169LeftChange r169KeepTransport
  exact r169Frame_commonPolar p _ _ _ _ _ _ _ _ _ k g hB hX ho ho'
    (r169MarkedLeftChange_cross p v c cs ds es hc hd he hv hsub) (r168MarkedWeightInverse_spec ds hm) hi hg x y

theorem r169RightChange_projectionFactor (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k g : TreeR QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hsub : ∀ i, InL i ds → InL i es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hg : k*g = r168MarkedResidualInverse cs es * (((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) +
      -((𝟙 + -r164MarkedShellReciprocal ds)*((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal cs)))))
    (x y : TreeR QStar) :
    let A := r165ShellMode p v c cs
    let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
    r168DiagonalProjection p A Y (r168MarkedWeightInverse cs) (r168MarkedResidualInverse cs es) (r169Frame p A X x y) =
      r169RightChange p v c cs ds es k (r169Frame p A X x (g*y)) := by
  dsimp only
  obtain ⟨hA,ho,hX⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,ho',_⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  unfold r169RightChange r169KeepTransport
  exact r169Frame_commonPolar p _ _ _ _ _ _ _ _ _ k g hA hX ho ho'
    (r169MarkedRightChange_cross p v c cs ds es hc hd he hv hsub) (r168MarkedWeightInverse_spec cs hb)
    (r168MarkedResidualInverse_spec cs ds hm) hg x y

end Rootless
end LocalStar
