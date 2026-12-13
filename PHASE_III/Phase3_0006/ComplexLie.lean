import Phase3_0006.ChainHilbert
import Rootless_Global.G647HaarQuaternionLieBridge

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3f_outer_on_frame (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r187OuterSkew p B A (r169Frame p A B x y) = r169Frame p A B (-y) x := by
  obtain ⟨ha,hb⟩ := r174Frame_coord p A B h x y
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [p3b_outer_skew_pair,omegaHaarCompletion_pair_comm p A (r169Frame p A B x y),ha,
    omegaHaarCompletion_pair_comm p B (r169Frame p A B x y),hb,r169Frame_pair_right,neg_mul]
  exact add_comm _ _

theorem p3f_outer_square_on_frame (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    r187OuterSkew p B A (r187OuterSkew p B A (r169Frame p A B x y)) = r169Frame p A B (-x) (-y) := by
  rw [p3f_outer_on_frame p A B h,p3f_outer_on_frame p A B h]

theorem p3f_outer_frame_energy_pair (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair p (r187OuterSkew p B A (r169Frame p A B x y)) (r187OuterSkew p B A (r169Frame p A B s t)) =
      omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B s t) := by
  rw [p3f_outer_on_frame p A B h,p3f_outer_on_frame p A B h,
    r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2,
    neg_mul_neg]
  simp only [one_mul]
  exact add_comm _ _

def p3fPairJ (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) (X : R174Vector o) : R174Vector o :=
  r187OuterSkew o (p3fUnitIncrement o b π (TreeN.succ n)) (p3fUnitIncrement o b π n) X

theorem p3f_pairJ_left (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    p3fPairJ o b (x::ρ) n (p3fUnitIncrement o b (x::ρ) n) = p3fUnitIncrement o b (x::ρ) (TreeN.succ n) := by
  unfold p3fPairJ
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [p3b_outer_skew_pair,p3f_unit_increment_self,
    omegaHaarCompletion_pair_comm o (p3fUnitIncrement o b (x::ρ) (TreeN.succ n)) (p3fUnitIncrement o b (x::ρ) n),
    p3f_unit_increment_pair_zero o b (x::ρ) n (TreeN.succ n) (TreeN.lt_succ_self n),one_mul,zero_mul,neg_zero,add_zero]

theorem p3f_pairJ_cut_left (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    p3dProjector o b (x::ρ) (TreeN.succ n) (p3fPairJ o b (x::ρ) n (p3fUnitIncrement o b (x::ρ) n)) = omegaHaarCompletion_zero o := by
  rw [p3f_pairJ_left,p3f_unit_projector_killed o b (x::ρ) (TreeN.succ n) (TreeN.succ n) (TreeN.le_refl _)]

theorem p3f_pairJ_cut_right (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    p3fPairJ o b (x::ρ) n (p3dProjector o b (x::ρ) (TreeN.succ n) (p3fUnitIncrement o b (x::ρ) n)) = p3fUnitIncrement o b (x::ρ) (TreeN.succ n) := by
  rw [p3f_unit_projector_fixed o b (x::ρ) (TreeN.succ n) n (TreeN.lt_succ_self n),p3f_pairJ_left]

theorem p3f_unit_increment_bracket (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (i j k : TreeN) (hij : i ≠ j) (hik : i ≠ k) (X : R174Vector o) :
    omegaHaarOperatorBracket o (r187OuterSkew o (p3fUnitIncrement o b (x::ρ) j) (p3fUnitIncrement o b (x::ρ) i))
      (r187OuterSkew o (p3fUnitIncrement o b (x::ρ) k) (p3fUnitIncrement o b (x::ρ) i)) X =
      r187OuterSkew o (p3fUnitIncrement o b (x::ρ) k) (p3fUnitIncrement o b (x::ρ) j) X := by
  rw [p3b_outer_bracket_common o _ _ _ X (p3f_unit_increment_pair_distinct o b (x::ρ) i j hij)
    (p3f_unit_increment_pair_distinct o b (x::ρ) i k hik),p3f_unit_increment_self,omegaHaarCompletion_scale_one]

theorem p3f_frame4_bivector_faithful (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (B C : Cliff.Biv R175Scalar)
    (h : ∀ U, r175BivAction o (p3fFrame4 o b x ρ) B U = r175BivAction o (p3fFrame4 o b x ρ) C U) : B = C :=
  r175BivAction_faithful o (p3fFrame4 o b x ρ) B C h

theorem p3f_frame4_bivector_bracket (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (B C : Cliff.Biv R175Scalar) (U : R174Vector o) :
    omegaHaarOperatorBracket o (r175BivAction o (p3fFrame4 o b x ρ) B) (r175BivAction o (p3fFrame4 o b x ρ) C) U =
      r175BivAction o (p3fFrame4 o b x ρ) (r175Bracket B C) U :=
  (r175BivAction_bracket o (p3fFrame4 o b x ρ) B C U).symm

def p3fFrame4Complex (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) : R165Endo o :=
  r175BivAction o (p3fFrame4 o b x ρ) (Cliff.addB r175E12 r175E34)

theorem p3f_frame4_complex_apply (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (v : R175Coordinates) :
    p3fFrame4Complex o b x ρ (r175Embed o (p3fFrame4 o b x ρ) v) =
      r175Embed o (p3fFrame4 o b x ρ) ⟨v.y2,-v.y1,v.y4,-v.y3⟩ := by
  unfold p3fFrame4Complex r175BivAction
  rw [r175Coords_embed]
  apply congrArg (r175Embed o (p3fFrame4 o b x ρ))
  cases v
  simp only [Cliff.actG,Cliff.addB,r175E12,r175E34,zero_add,add_zero,one_mul,zero_mul,neg_zero]

theorem p3f_frame4_complex_square (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (v : R175Coordinates) :
    p3fFrame4Complex o b x ρ (p3fFrame4Complex o b x ρ (r175Embed o (p3fFrame4 o b x ρ) v)) =
      r175Embed o (p3fFrame4 o b x ρ) ⟨-v.y1,-v.y2,-v.y3,-v.y4⟩ := by
  rw [p3f_frame4_complex_apply,p3f_frame4_complex_apply]

theorem p3f_outer_tail_norm_witness (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    let A := omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n)
    let U := r249Eta o b π
    let N := TreeR.ofQ (r249NormSq b (Word.depth π))
    let B := TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n))
    omegaHaarCompletion_pair o (r187OuterSkew o A U U) (r187OuterSkew o A U U) = N*(N*B + -(B*B)) := by
  dsimp only
  let A := omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n)
  let U := r249Eta o b π
  let N := TreeR.ofQ (r249NormSq b (Word.depth π))
  let B := TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n))
  have hAA : omegaHaarCompletion_pair o A A = B := by
    rw [omegaHaarCompletion_pair_self]
    exact p3c_arity_limit_exact_tail o b π n
  have hAU : omegaHaarCompletion_pair o A U = B := p3f_tail_pair_ancestor o b π n
  have hUA : omegaHaarCompletion_pair o U A = B := (omegaHaarCompletion_pair_comm o U A).trans hAU
  have hUU : omegaHaarCompletion_pair o U U = N := r249_eta_norm o b π
  change omegaHaarCompletion_pair o (r187OuterSkew o A U U) (r187OuterSkew o A U U) = N*(N*B + -(B*B))
  rw [p3b_outer_skew_pair o A U (r187OuterSkew o A U U) U,
    omegaHaarCompletion_pair_comm o (r187OuterSkew o A U U) A,
    omegaHaarCompletion_pair_comm o (r187OuterSkew o A U U) U,
    p3b_outer_skew_pair o A U A U,p3b_outer_skew_pair o A U U U,hAA,hAU,hUA,hUU]
  have hz : N*B + -(B*N) = 𝟘 := by rw [mul_comm B N,add_neg_cancel]
  rw [hz,mul_zero,neg_zero,add_zero]


theorem p3f_frame4_quaternion_action (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (B : r175Biv) (U : R174Vector o) :
    let v := r175Coords o (p3fFrame4 o b x ρ) U
    let w := r175Coords o (p3fFrame4 o b x ρ) (r175BivAction o (p3fFrame4 o b x ρ) B U)
    Quat.addH (r175ToHamilton w) (r175ToHamilton w) =
      Quat.negH (Quat.addH (Quat.hmulS 𝟙 (r175QuatPlus 𝟘 B) (r175ToHamilton v))
        (Quat.hmulS 𝟙 (r175ToHamilton v) (r175QuatMinus 𝟘 B))) :=
  r175QuaternionAction_global o (p3fFrame4 o b x ρ) B U

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3f_outer_on_frame
#print axioms LocalStar.Rootless.p3f_outer_square_on_frame
#print axioms LocalStar.Rootless.p3f_outer_frame_energy_pair
#print axioms LocalStar.Rootless.p3fPairJ
#print axioms LocalStar.Rootless.p3f_pairJ_left
#print axioms LocalStar.Rootless.p3f_pairJ_cut_left
#print axioms LocalStar.Rootless.p3f_pairJ_cut_right
#print axioms LocalStar.Rootless.p3f_unit_increment_bracket
#print axioms LocalStar.Rootless.p3f_frame4_bivector_faithful
#print axioms LocalStar.Rootless.p3f_frame4_bivector_bracket
#print axioms LocalStar.Rootless.p3fFrame4Complex
#print axioms LocalStar.Rootless.p3f_frame4_complex_apply
#print axioms LocalStar.Rootless.p3f_frame4_complex_square
#print axioms LocalStar.Rootless.p3f_outer_tail_norm_witness
#print axioms LocalStar.Rootless.p3f_frame4_quaternion_action
