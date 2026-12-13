import Rootless_Global.G644HaarBivectorCoordinateBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r175Wedge {K : Type} [Add K] [Mul K] [Neg K] (x y : Cliff.V4 K) : Cliff.Biv K :=
  ⟨x.y1*y.y2 + -(y.y1*x.y2),x.y1*y.y3 + -(y.y1*x.y3),x.y2*y.y3 + -(y.y2*x.y3),
    x.y1*y.y4 + -(y.y1*x.y4),x.y2*y.y4 + -(y.y2*x.y4),x.y3*y.y4 + -(y.y3*x.y4)⟩

def r175Dot {K : Type} [Add K] [Mul K] (x y : Cliff.V4 K) : K :=
  (x.y1*y.y1+x.y2*y.y2)+(x.y3*y.y3+x.y4*y.y4)

def r175SimpleAction (p : OmegaNode TreeN.zero) (A B U : R174Vector p) :=
  r169Frame p A B (omegaHaarCompletion_pair p U B) (-omegaHaarCompletion_pair p U A)

theorem r175SimpleSkew_cert :
    polyCheck (vv i1*vv i2+(-vv i0)*vv i3) (-(vv i3*vv i0+(-vv i2)*vv i1))=true := by decide +kernel

theorem r175SimpleAction_skew (p : OmegaNode TreeN.zero) (A B : R174Vector p) :
    OmegaHaarSkewOperator p (r175SimpleAction p A B) := by
  intro U V
  unfold r175SimpleAction
  rw [r169Frame_pair_left,r169Frame_pair_right,omegaHaarCompletion_pair_comm p A V,
    omegaHaarCompletion_pair_comm p B V]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p U A,omegaHaarCompletion_pair p U B,
    omegaHaarCompletion_pair p V A,omegaHaarCompletion_pair p V B]) r175SimpleSkew_cert

theorem r175Embed_dot (p : OmegaNode TreeN.zero) (F : R175Frame p) (x : R175Coordinates) (U : R174Vector p) :
    omegaHaarCompletion_pair p U (r175Embed p F x)=r175Dot x (r175Coords p F U) := by
  rw [omegaHaarCompletion_pair_comm p U _,r175Embed_pair_left,
    omegaHaarCompletion_pair_comm p F.a U,omegaHaarCompletion_pair_comm p F.b U,
    omegaHaarCompletion_pair_comm p F.c U,omegaHaarCompletion_pair_comm p F.d U]
  rfl

theorem r175Wedge_cert :
    Cliff.checkV (Cliff.actG PE.one PE.one PE.one PE.one (r175Wedge Cliff.sYv Cliff.sZv)
      ⟨vv i0,vv i1,vv i2,vv i3⟩)
      (Cliff.addV4 (Cliff.smulV4 (r175Dot Cliff.sZv ⟨vv i0,vv i1,vv i2,vv i3⟩) Cliff.sYv)
        (Cliff.smulV4 (-(r175Dot Cliff.sYv ⟨vv i0,vv i1,vv i2,vv i3⟩)) Cliff.sZv))=true := by decide +kernel

theorem r175Wedge_action (x y v : R175Coordinates) :
    Cliff.actG 𝟙 𝟙 𝟙 𝟙 (r175Wedge x y) v =
      Cliff.addV4 (Cliff.smulV4 (r175Dot y v) x) (Cliff.smulV4 (-(r175Dot x v)) y) := by
  have h := Cliff.eqV_of_check (lookup ([v.y1,v.y2,v.y3,v.y4,𝟘,𝟘] ++ Cliff.vToL y ++ [𝟘,𝟘] ++ Cliff.vToL x)) r175Wedge_cert
  exact h

theorem r175Embed_linearCombination_cert :
  polyCheck (((vv i0*vv i2+vv i1*vv i6)*vv i10+(vv i0*vv i3+vv i1*vv i7)*vv i11)+
    ((vv i0*vv i4+vv i1*vv i8)*vv i12+(vv i0*vv i5+vv i1*vv i9)*vv i13))
    (vv i0*((vv i2*vv i10+vv i3*vv i11)+(vv i4*vv i12+vv i5*vv i13))+
      vv i1*((vv i6*vv i10+vv i7*vv i11)+(vv i8*vv i12+vv i9*vv i13)))=true := by decide +kernel

theorem r175Embed_linearCombination (p : OmegaNode TreeN.zero) (F : R175Frame p) (x y : R175Coordinates)
    (s t : R175Scalar) : r175Embed p F (Cliff.addV4 (Cliff.smulV4 s x) (Cliff.smulV4 t y)) =
      r169Frame p (r175Embed p F x) (r175Embed p F y) s t := by
  apply omegaHaarCompletion_pair_ext p
  intro U
  rw [omegaHaarCompletion_pair_comm p U (r175Embed p F (Cliff.addV4 (Cliff.smulV4 s x) (Cliff.smulV4 t y))),
    omegaHaarCompletion_pair_comm p U (r169Frame p (r175Embed p F x) (r175Embed p F y) s t),
    r175Embed_pair_left,r169Frame_pair_left]
  simp only [r175Embed_pair_left]
  exact polyCheck_sound (lookup ([s,t] ++ Cliff.vToL x ++ Cliff.vToL y ++
    [omegaHaarCompletion_pair p F.a U,omegaHaarCompletion_pair p F.b U,
      omegaHaarCompletion_pair p F.c U,omegaHaarCompletion_pair p F.d U])) r175Embed_linearCombination_cert

theorem r175SimpleAction_bridge (p : OmegaNode TreeN.zero) (F : R175Frame p) (x y : R175Coordinates) (U : R174Vector p) :
    r175BivAction p F (r175Wedge x y) U = r175SimpleAction p (r175Embed p F x) (r175Embed p F y) U := by
  unfold r175BivAction r175SimpleAction
  rw [r175Wedge_action,r175Embed_linearCombination,r175Embed_dot,r175Embed_dot]

theorem r175SimpleAction_neg_second_cert :
    polyCheck ((-vv i1)*vv i2+(-vv i0)*(-vv i3)) (-(vv i1*vv i2+(-vv i0)*vv i3))=true := by decide +kernel

theorem r175SimpleAction_neg_second (p : OmegaNode TreeN.zero) (A B U : R174Vector p) :
    r175SimpleAction p A (omegaHaarCompletion_neg p B) U = omegaHaarCompletion_neg p (r175SimpleAction p A B U) := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r175SimpleAction
  rw [omegaHaarCompletion_pair_neg_right p V _,r169Frame_pair_right,r169Frame_pair_right,
    omegaHaarCompletion_pair_neg_right p U B,omegaHaarCompletion_pair_neg_right p V B]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p U A,omegaHaarCompletion_pair p U B,
    omegaHaarCompletion_pair p V A,omegaHaarCompletion_pair p V B]) r175SimpleAction_neg_second_cert


theorem r175Dot_qd (x y : R175Coordinates) :
    r175Dot x y = Cliff.qdV 𝟙 𝟙 𝟙 𝟙 x y := by
  unfold r175Dot Cliff.qdV Cliff.qd
  simp only [one_mul,add_assoc]

theorem r175Dot_comm (x y : R175Coordinates) : r175Dot x y=r175Dot y x := by
  unfold r175Dot
  rw [mul_comm x.y1 y.y1,mul_comm x.y2 y.y2,mul_comm x.y3 y.y3,mul_comm x.y4 y.y4]

theorem r175BivAction_skew (p : OmegaNode TreeN.zero) (F : R175Frame p) (B : Cliff.Biv R175Scalar) :
    OmegaHaarSkewOperator p (r175BivAction p F B) := by
  intro U V
  unfold r175BivAction
  rw [omegaHaarCompletion_pair_comm p (r175Embed p F _) V]
  simp only [r175Embed_dot]
  rw [r175Dot_comm (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B (r175Coords p F V)) (r175Coords p F U)]
  simp only [r175Dot_qd]
  exact Cliff.actG_skew 𝟙 𝟙 𝟙 𝟙 B (r175Coords p F U) (r175Coords p F V)

theorem r175BivAction_faithful (p : OmegaNode TreeN.zero) (F : R175Frame p) (B C : Cliff.Biv R175Scalar)
    (h : ∀ U, r175BivAction p F B U=r175BivAction p F C U) : B=C := by
  have hh (x : R175Coordinates) := congrArg (r175Coords p F) (h (r175Embed p F x))
  simp only [r175BivAction,r175Coords_embed] at hh
  have h2 := hh ⟨𝟘,𝟙,𝟘,𝟘⟩
  have h3 := hh ⟨𝟘,𝟘,𝟙,𝟘⟩
  have h4 := hh ⟨𝟘,𝟘,𝟘,𝟙⟩
  simp only [Cliff.actG,mul_one,mul_zero,neg_zero,zero_add,add_zero] at h2 h3 h4
  exact Cliff.biv_ext (congrArg Cliff.V4.y1 h2) (congrArg Cliff.V4.y1 h3) (congrArg Cliff.V4.y2 h3)
    (congrArg Cliff.V4.y1 h4) (congrArg Cliff.V4.y2 h4) (congrArg Cliff.V4.y3 h4)

end Rootless
end LocalStar
