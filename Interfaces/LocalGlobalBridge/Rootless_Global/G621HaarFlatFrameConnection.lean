import Rootless_Global.G615HaarPolarFrameTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r170OrthonormalFrame (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) : Prop :=
  omegaHaarCompletion_pair p A A = 𝟙 ∧ omegaHaarCompletion_pair p B B = 𝟙 ∧
    omegaHaarCompletion_pair p B A = 𝟘

def r170FlatTransfer (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (U : OmegaHaarNamedEnergyCompletion p) :=
  r169FrameTransport p A B C D 𝟙 𝟙 𝟙 U

theorem r170FlatTransfer_coordinates (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r170FlatTransfer p A B C D (r169Frame p A B x y) = r169Frame p C D x y := by
  unfold r170FlatTransfer
  rw [r169FrameTransport_coordinates p A B C D 𝟙 𝟙 𝟙 𝟙 𝟙 h.1 h.2.1 h.2.2 (one_mul 𝟙) (one_mul 𝟙),one_mul]

theorem r170FlatTransfer_pair (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (h : r170OrthonormalFrame p A B) (h' : r170OrthonormalFrame p C D) (x y z w : TreeR QStar) :
    omegaHaarCompletion_pair p (r170FlatTransfer p A B C D (r169Frame p A B x y))
      (r170FlatTransfer p A B C D (r169Frame p A B z w)) =
      omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B z w) := by
  rw [r170FlatTransfer_coordinates p A B C D h,r170FlatTransfer_coordinates p A B C D h,
    r169Frame_pair p C D 𝟙 𝟙 h'.1 h'.2.1 h'.2.2,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2]

theorem r170FlatTransfer_comp (p : OmegaNode TreeN.zero) (A B C D F G : OmegaHaarNamedEnergyCompletion p)
    (h : r170OrthonormalFrame p A B) (h' : r170OrthonormalFrame p C D) (x y : TreeR QStar) :
    r170FlatTransfer p C D F G (r170FlatTransfer p A B C D (r169Frame p A B x y)) =
      r170FlatTransfer p A B F G (r169Frame p A B x y) := by
  rw [r170FlatTransfer_coordinates p A B C D h,r170FlatTransfer_coordinates p C D F G h',
    r170FlatTransfer_coordinates p A B F G h]

theorem r170FlatTransfer_reverse (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (h : r170OrthonormalFrame p A B) (h' : r170OrthonormalFrame p C D) (x y : TreeR QStar) :
    r170FlatTransfer p C D A B (r170FlatTransfer p A B C D (r169Frame p A B x y)) = r169Frame p A B x y := by
  rw [r170FlatTransfer_comp p A B C D A B h h',r170FlatTransfer_coordinates p A B A B h]

theorem r170FlatTransfer_rectangle (p : OmegaNode TreeN.zero)
    (A B C D F G X Y : OmegaHaarNamedEnergyCompletion p)
    (h : r170OrthonormalFrame p A B) (hc : r170OrthonormalFrame p C D) (hf : r170OrthonormalFrame p F G)
    (x y : TreeR QStar) :
    r170FlatTransfer p C D X Y (r170FlatTransfer p A B C D (r169Frame p A B x y)) =
      r170FlatTransfer p F G X Y (r170FlatTransfer p A B F G (r169Frame p A B x y)) := by
  rw [r170FlatTransfer_comp p A B C D X Y h hc,r170FlatTransfer_comp p A B F G X Y h hf]

theorem r170NormalizeFrame (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (a b r s : TreeR QStar) (ha : omegaHaarCompletion_pair p A A=a)
    (hb : omegaHaarCompletion_pair p B B=b) (ho : omegaHaarCompletion_pair p B A=𝟘)
    (hr : (r*r)*a=𝟙) (hs : (s*s)*b=𝟙) :
    r170OrthonormalFrame p (omegaHaarCompletion_scale p r A) (omegaHaarCompletion_scale p s B) := by
  unfold r170OrthonormalFrame
  constructor
  · rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,ha,← mul_assoc,hr]
  constructor
  · rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hb,← mul_assoc,hs]
  · rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,ho,mul_zero,mul_zero]

theorem r170MarkedNormalizedFrame (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs) (r s : TreeR QStar)
    (hr : (r*r)*(𝟙 + -r164MarkedShellReciprocal cs)=𝟙)
    (hs : (s*s)*((𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*
      (𝟙 + -r164MarkedShellReciprocal ds))))=𝟙) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let Y := r168Residual p B A (𝟙 + -r164MarkedShellReciprocal ds)
    r170OrthonormalFrame p (omegaHaarCompletion_scale p r A) (omegaHaarCompletion_scale p s Y) := by
  dsimp only
  obtain ⟨hA,ho,hY⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  exact r170NormalizeFrame p _ _ _ _ r s hA hY ho hr hs

end Rootless
end LocalStar
