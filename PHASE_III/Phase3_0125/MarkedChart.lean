import Phase3_0006.ChainHilbert
import Rootless_Global.G663HaarSignedFrameReflection

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero) (F : R175Frame o)

theorem p3ea_chart_pair (x y : R175Coordinates) :
    omegaHaarCompletion_pair o (r175Embed o F x) (r175Embed o F y) =
      (x.y1*y.y1+x.y2*y.y2)+(x.y3*y.y3+x.y4*y.y4) := by
  have h := r175Coords_embed o F y
  have h1 := congrArg Cliff.V4.y1 h
  have h2 := congrArg Cliff.V4.y2 h
  have h3 := congrArg Cliff.V4.y3 h
  have h4 := congrArg Cliff.V4.y4 h
  change omegaHaarCompletion_pair o (r175Embed o F y) F.a = y.y1 at h1
  change omegaHaarCompletion_pair o (r175Embed o F y) F.b = y.y2 at h2
  change omegaHaarCompletion_pair o (r175Embed o F y) F.c = y.y3 at h3
  change omegaHaarCompletion_pair o (r175Embed o F y) F.d = y.y4 at h4
  rw [r175Embed_pair_left,omegaHaarCompletion_pair_comm o F.a (r175Embed o F y),
    omegaHaarCompletion_pair_comm o F.b (r175Embed o F y),
    omegaHaarCompletion_pair_comm o F.c (r175Embed o F y),
    omegaHaarCompletion_pair_comm o F.d (r175Embed o F y),h1,h2,h3,h4]

theorem p3ea_chart_signed_pair (P : R165Endo o) (hP : R165SelfAdjoint o P)
    (ha : P F.a = F.a) (hb : P F.b = omegaHaarCompletion_zero o)
    (hc : P F.c = omegaHaarCompletion_zero o) (hd : P F.d = omegaHaarCompletion_zero o)
    (x y : R175Coordinates) :
    r176TwistedPair o (r165ProjectorReflection o P) (r175Embed o F x) (r175Embed o F y) =
      (x.y1*y.y1 + -(x.y2*y.y2)) + (-(x.y3*y.y3) + -(x.y4*y.y4)) := by
  unfold r176TwistedPair
  rw [r177Lorentz_frame_diagonal o F P hP ha hb hc hd,p3ea_chart_pair]
  change (x.y1*(𝟙*y.y1)+x.y2*((-𝟙)*y.y2))+(x.y3*((-𝟙)*y.y3)+x.y4*((-𝟙)*y.y4)) = _
  simp only [one_mul,neg_mul,mul_neg]
end

theorem p3ea_increment_signed_pair (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x y : R175Coordinates) :
    r176TwistedPair o (r165ProjectorReflection o (p3dProjector o b (c::ρ) TreeN.one))
      (r175Embed o (p3fFrame4 o b c ρ) x) (r175Embed o (p3fFrame4 o b c ρ) y) =
      (x.y1*y.y1 + -(x.y2*y.y2)) + (-(x.y3*y.y3) + -(x.y4*y.y4)) := by
  apply p3ea_chart_signed_pair
  · exact omegaHaarCompletion_reminimize_selfAdjoint o _
  · exact p3f_unit_projector_fixed o b (c::ρ) _ _ (by decide)
  · exact p3f_unit_projector_killed o b (c::ρ) _ _ (by decide)
  · exact p3f_unit_projector_killed o b (c::ρ) _ _ (by decide)
  · exact p3f_unit_projector_killed o b (c::ρ) _ _ (by decide)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ea_chart_pair
#print axioms LocalStar.Rootless.p3ea_chart_signed_pair
#print axioms LocalStar.Rootless.p3ea_increment_signed_pair
