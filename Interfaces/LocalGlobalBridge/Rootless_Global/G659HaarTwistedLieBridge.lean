import Rootless_Global.G658HaarMarkedLorentzRotationObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r177Reflection_selfAdjoint (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) : R165SelfAdjoint p (r165ProjectorReflection p P) := by
  intro U V
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    hP U V,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem r177Reflection_projector (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U : R174Vector p) :
    P (r165ProjectorReflection p P U)=P U := by
  unfold r165ProjectorReflection
  rw [r165SelfAdjoint_difference p P hP,r165SelfAdjoint_scale p P hP,hi]
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem r177Reflection_pair_right (p : OmegaNode TreeN.zero) (P : R165Endo p) (U V : R174Vector p) :
    omegaHaarCompletion_pair p U (r165ProjectorReflection p P V)=
      omegaRealTwo*omegaHaarCompletion_pair p U (P V)+ -omegaHaarCompletion_pair p U V :=
  r176Reflection_pair p P U V

theorem r177Reflection_involution (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U : R174Vector p) :
    r165ProjectorReflection p P (r165ProjectorReflection p P U)=U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [r177Reflection_pair_right p P V (r165ProjectorReflection p P U),
    r177Reflection_projector p P hP hi,r177Reflection_pair_right p P V U,
    neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem r177Twist_skew_iff (p : OmegaNode TreeN.zero) (S L : R165Endo p)
    (hS : R165SelfAdjoint p S) (hi : ∀ U, S (S U)=U) :
    OmegaHaarSkewOperator p L ↔ r176TwistedSkew p S (fun U => S (L U)) := by
  constructor
  · intro h U V
    unfold r176TwistedPair
    rw [hS (L U) (S V),hi V,hi (L V)]
    exact h U V
  · intro h U V
    have hh := h U V
    unfold r176TwistedPair at hh
    rw [hS (L U) (S V),hi V,hi (L V)] at hh
    exact hh

theorem r177MarkedTwist_skew_iff (p v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hc : NodupL cs) (L : R165Endo p) :
    let P := r164MarkedShellProjector p v cs
    let S := r165ProjectorReflection p P
    OmegaHaarSkewOperator p L ↔ r176TwistedSkew p S (fun U => S (L U)) := by
  dsimp only
  exact r177Twist_skew_iff p _ L
    (r177Reflection_selfAdjoint p _ (r164MarkedShellProjector_selfAdjoint p v cs))
    (r177Reflection_involution p _ (r164MarkedShellProjector_selfAdjoint p v cs)
      (r164MarkedShellProjector_idem p v cs hc))

def r177SignedAction (p : OmegaNode TreeN.zero) (F : R175Frame p) (g : R175Coordinates)
    (B : r175Biv) (U : R174Vector p) : R174Vector p :=
  r175Embed p F (Cliff.actG g.y1 g.y2 g.y3 g.y4 B (r175Coords p F U))

theorem r177SignedAction_bracket (p : OmegaNode TreeN.zero) (F : R175Frame p) (g : R175Coordinates)
    (B C : r175Biv) (U : R174Vector p) :
    r177SignedAction p F g (Cliff.bbrG g.y1 g.y2 g.y3 g.y4 B C) U =
      omegaHaarOperatorBracket p (r177SignedAction p F g B) (r177SignedAction p F g C) U := by
  unfold omegaHaarOperatorBracket r177SignedAction
  rw [r175Coords_embed,r175Coords_embed,r175Embed_difference,Cliff.actG_bbr]

theorem r177SignedAction_faithful (p : OmegaNode TreeN.zero) (F : R175Frame p)
    (g : R175Coordinates) (B C : r175Biv) (h2n : g.y2≠𝟘) (h3n : g.y3≠𝟘) (h4n : g.y4≠𝟘)
    (h : ∀ U, r177SignedAction p F g B U=r177SignedAction p F g C U) : B=C := by
  have hc (s x y : R175Scalar) (hs : s≠𝟘) (he : x*s=y*s) : x=y := by
    apply TreeR.mul_left_cancel_of_ne hs
    rw [mul_comm s x,mul_comm s y]
    exact he
  have hh (x : R175Coordinates) := congrArg (r175Coords p F) (h (r175Embed p F x))
  simp only [r177SignedAction,r175Coords_embed] at hh
  have h2 := hh ⟨𝟘,𝟙,𝟘,𝟘⟩
  have h3 := hh ⟨𝟘,𝟘,𝟙,𝟘⟩
  have h4 := hh ⟨𝟘,𝟘,𝟘,𝟙⟩
  simp only [Cliff.actG,mul_one,mul_zero,neg_zero,zero_add,add_zero] at h2 h3 h4
  exact Cliff.biv_ext (hc _ _ _ h2n (congrArg Cliff.V4.y1 h2))
    (hc _ _ _ h3n (congrArg Cliff.V4.y1 h3)) (hc _ _ _ h3n (congrArg Cliff.V4.y2 h3))
    (hc _ _ _ h4n (congrArg Cliff.V4.y1 h4)) (hc _ _ _ h4n (congrArg Cliff.V4.y2 h4))
    (hc _ _ _ h4n (congrArg Cliff.V4.y3 h4))

def r177SignVector {K : Type} [Mul K] (g x : Cliff.V4 K) : Cliff.V4 K :=
  ⟨g.y1*x.y1,g.y2*x.y2,g.y3*x.y3,g.y4*x.y4⟩

def r177SignBiv {K : Type} [Mul K] (g : Cliff.V4 K) (B : Cliff.Biv K) : Cliff.Biv K :=
  ⟨(g.y1*g.y2)*B.b12,(g.y1*g.y3)*B.b13,(g.y2*g.y3)*B.b23,
    (g.y1*g.y4)*B.b14,(g.y2*g.y4)*B.b24,(g.y3*g.y4)*B.b34⟩

theorem r177SignAction_cert : Cliff.checkV
    (Cliff.actG (vv i0) (vv i1) (vv i2) (vv i3)
      (r177SignBiv ⟨vv i0,vv i1,vv i2,vv i3⟩ ⟨vv i4,vv i5,vv i6,vv i7,vv i8,vv i9⟩)
      ⟨vv i10,vv i11,vv i12,vv i13⟩)
    (r177SignVector ⟨vv i0,vv i1,vv i2,vv i3⟩
      (Cliff.actG (vv i0*vv i0) (vv i1*vv i1) (vv i2*vv i2) (vv i3*vv i3)
        ⟨vv i4,vv i5,vv i6,vv i7,vv i8,vv i9⟩ ⟨vv i10,vv i11,vv i12,vv i13⟩))=true := by decide +kernel

theorem r177SignAction (g x : R175Coordinates) (B : r175Biv)
    (h1 : g.y1*g.y1=𝟙) (h2 : g.y2*g.y2=𝟙) (h3 : g.y3*g.y3=𝟙) (h4 : g.y4*g.y4=𝟙) :
    Cliff.actG g.y1 g.y2 g.y3 g.y4 (r177SignBiv g B) x =
      r177SignVector g (Cliff.actG 𝟙 𝟙 𝟙 𝟙 B x) := by
  have h : Cliff.actG g.y1 g.y2 g.y3 g.y4 (r177SignBiv g B) x =
      r177SignVector g (Cliff.actG (g.y1*g.y1) (g.y2*g.y2) (g.y3*g.y3) (g.y4*g.y4) B x) := by
    have he := Cliff.eqV_of_check (lookup [g.y1,g.y2,g.y3,g.y4,B.b12,B.b13,B.b23,B.b14,B.b24,B.b34,
      x.y1,x.y2,x.y3,x.y4]) r177SignAction_cert
    exact he
  rw [h,h1,h2,h3,h4]

theorem r177SignedAction_twist (p : OmegaNode TreeN.zero) (F : R175Frame p) (g : R175Coordinates)
    (S : R165Endo p) (B : r175Biv) (U : R174Vector p)
    (h1 : g.y1*g.y1=𝟙) (h2 : g.y2*g.y2=𝟙) (h3 : g.y3*g.y3=𝟙) (h4 : g.y4*g.y4=𝟙)
    (hS : ∀ x, S (r175Embed p F x)=r175Embed p F (r177SignVector g x)) :
    r177SignedAction p F g (r177SignBiv g B) U=S (r175BivAction p F B U) := by
  unfold r177SignedAction r175BivAction
  rw [r177SignAction g _ B h1 h2 h3 h4,hS]

theorem r177MarkedTwist_simple_skew (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (A B : R174Vector p) :
    r176TwistedSkew p (r165ProjectorReflection p (r164MarkedShellProjector p v cs))
      (fun U => r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r175SimpleAction p A B U)) :=
  (r177MarkedTwist_skew_iff p v cs hc (r175SimpleAction p A B)).mp (r175SimpleAction_skew p A B)

end Rootless
end LocalStar
