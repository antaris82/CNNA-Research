import Rootless_Global.G643HaarRotationFrameCovariance
import LocalStar.CliffordBivectorLie
import LocalStar.QuaternionLie

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

abbrev R175Scalar := TreeR QStar
abbrev R175Coordinates := Cliff.V4 R175Scalar

structure R175Frame (p : OmegaNode TreeN.zero) where
  a : R174Vector p
  b : R174Vector p
  c : R174Vector p
  d : R174Vector p
  ab : r170OrthonormalFrame p a b
  cd : r170OrthonormalFrame p c d
  ac : omegaHaarCompletion_pair p a c = 𝟘
  ad : omegaHaarCompletion_pair p a d = 𝟘
  bc : omegaHaarCompletion_pair p b c = 𝟘
  bd : omegaHaarCompletion_pair p b d = 𝟘

def r175Embed (p : OmegaNode TreeN.zero) (F : R175Frame p) (x : R175Coordinates) : R174Vector p :=
  omegaHaarCompletion_add p (r169Frame p F.a F.b x.y1 x.y2) (r169Frame p F.c F.d x.y3 x.y4)

def r175Coords (p : OmegaNode TreeN.zero) (F : R175Frame p) (U : R174Vector p) : R175Coordinates :=
  ⟨omegaHaarCompletion_pair p U F.a, omegaHaarCompletion_pair p U F.b,
    omegaHaarCompletion_pair p U F.c, omegaHaarCompletion_pair p U F.d⟩

theorem r175Embed_pair_left (p : OmegaNode TreeN.zero) (F : R175Frame p) (x : R175Coordinates) (U : R174Vector p) :
    omegaHaarCompletion_pair p (r175Embed p F x) U =
      (x.y1*omegaHaarCompletion_pair p F.a U+x.y2*omegaHaarCompletion_pair p F.b U)+
      (x.y3*omegaHaarCompletion_pair p F.c U+x.y4*omegaHaarCompletion_pair p F.d U) := by
  unfold r175Embed
  rw [omegaHaarCompletion_pair_add_left,r169Frame_pair_left,r169Frame_pair_left]

theorem r175Coords_embed (p : OmegaNode TreeN.zero) (F : R175Frame p) (x : R175Coordinates) :
    r175Coords p F (r175Embed p F x)=x := by
  apply Cliff.v4_ext
  · change omegaHaarCompletion_pair p (r175Embed p F x) F.a=x.y1
    rw [r175Embed_pair_left,F.ab.1,F.ab.2.2,((omegaHaarCompletion_pair_comm p F.c F.a).trans F.ac),((omegaHaarCompletion_pair_comm p F.d F.a).trans F.ad)]
    simp only [mul_zero,mul_one,add_zero]
  · change omegaHaarCompletion_pair p (r175Embed p F x) F.b=x.y2
    rw [r175Embed_pair_left,((omegaHaarCompletion_pair_comm p F.a F.b).trans F.ab.2.2),F.ab.2.1,((omegaHaarCompletion_pair_comm p F.c F.b).trans F.bc),((omegaHaarCompletion_pair_comm p F.d F.b).trans F.bd)]
    simp only [mul_zero,mul_one,zero_add,add_zero]
  · change omegaHaarCompletion_pair p (r175Embed p F x) F.c=x.y3
    rw [r175Embed_pair_left,F.ac,F.bc,F.cd.1,F.cd.2.2]
    simp only [mul_zero,mul_one,zero_add,add_zero]
  · change omegaHaarCompletion_pair p (r175Embed p F x) F.d=x.y4
    rw [r175Embed_pair_left,F.ad,F.bd,((omegaHaarCompletion_pair_comm p F.c F.d).trans F.cd.2.2),F.cd.2.1]
    simp only [mul_zero,mul_one,zero_add,add_zero]

theorem r175Embed_injective (p : OmegaNode TreeN.zero) (F : R175Frame p) (x y : R175Coordinates)
    (h : r175Embed p F x=r175Embed p F y) : x=y := by
  have h' := congrArg (r175Coords p F) h
  rw [r175Coords_embed,r175Coords_embed] at h'
  exact h'

theorem r175Difference_cert :
    polyCheck (((PE.var i0*PE.var i8+PE.var i1*PE.var i9)+(PE.var i2*PE.var i10+PE.var i3*PE.var i11))+
      -((PE.var i4*PE.var i8+PE.var i5*PE.var i9)+(PE.var i6*PE.var i10+PE.var i7*PE.var i11)))
      ((((PE.var i0 + -PE.var i4)*PE.var i8)+((PE.var i1 + -PE.var i5)*PE.var i9))+
      (((PE.var i2 + -PE.var i6)*PE.var i10)+((PE.var i3 + -PE.var i7)*PE.var i11)))=true := by decide +kernel

theorem r175Embed_difference (p : OmegaNode TreeN.zero) (F : R175Frame p) (x y : R175Coordinates) :
    omegaHaarCompletion_difference p (r175Embed p F x) (r175Embed p F y) =
      r175Embed p F (Cliff.addV4 x (Cliff.negV4 y)) := by
  apply omegaHaarCompletion_pair_ext p
  intro U
  rw [omegaHaarCompletion_pair_difference_right]
  rw [omegaHaarCompletion_pair_comm p U (r175Embed p F x),omegaHaarCompletion_pair_comm p U (r175Embed p F y),
    omegaHaarCompletion_pair_comm p U (r175Embed p F (Cliff.addV4 x (Cliff.negV4 y)))]
  simp only [r175Embed_pair_left]
  change _ = (((x.y1 + -y.y1)*omegaHaarCompletion_pair p F.a U +
    (x.y2 + -y.y2)*omegaHaarCompletion_pair p F.b U)+((x.y3 + -y.y3)*omegaHaarCompletion_pair p F.c U+
    (x.y4 + -y.y4)*omegaHaarCompletion_pair p F.d U))
  exact polyCheck_sound (lookup [x.y1,x.y2,x.y3,x.y4,y.y1,y.y2,y.y3,y.y4,
    omegaHaarCompletion_pair p F.a U,omegaHaarCompletion_pair p F.b U,
    omegaHaarCompletion_pair p F.c U,omegaHaarCompletion_pair p F.d U]) r175Difference_cert

def r175BivAction (p : OmegaNode TreeN.zero) (F : R175Frame p) (B : Cliff.Biv R175Scalar) (U : R174Vector p) : R174Vector p :=
  r175Embed p F (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B (r175Coords p F U))

theorem r175BivAction_bracket (p : OmegaNode TreeN.zero) (F : R175Frame p) (B C : Cliff.Biv R175Scalar) (U : R174Vector p) :
    r175BivAction p F (Cliff.bbrG 𝟙 𝟙 𝟙 𝟙 B C) U =
      omegaHaarOperatorBracket p (r175BivAction p F B) (r175BivAction p F C) U := by
  unfold omegaHaarOperatorBracket r175BivAction
  rw [r175Coords_embed,r175Coords_embed,r175Embed_difference,Cliff.actG_bbr]

def r175ToHamilton {K : Type} (x : Cliff.V4 K) : Quat.H4 K := ⟨x.y1,x.y2,x.y3,x.y4⟩
def r175FromHamilton {K : Type} (x : Quat.H4 K) : Cliff.V4 K := ⟨x.a,x.x1,x.x2,x.x3⟩

theorem r175FromHamilton_to (x : R175Coordinates) : r175FromHamilton (r175ToHamilton x)=x := by cases x; rfl

theorem r175ToHamilton_from (x : Quat.H4 R175Scalar) : r175ToHamilton (r175FromHamilton x)=x := by cases x; rfl

end Rootless
end LocalStar
