import Phase3_0052.WeightedTail

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

def p3bbProfileC (b : TreeN) (π : R248Word b) : QStar :=
  r249NormSq b (Word.depth π) * (r249M b * inv (r249P b))

theorem p3bb_profileC_pos (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    (𝟘 : QStar) < p3bbProfileC b (x::ρ) :=
  TOField.mul_pos (r249C_norm_pos b x ρ) (TOField.mul_pos (TOField.natCast_pos (TreeN.zero_lt_succ b)) (r249C_iP_pos b))

private theorem p3bb_factor_cert : polyCheck (((((PE.var TreeN.zero)*((PE.var ((TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var ((TreeN.succ TreeN.zero)))*(PE.var ((TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var ((TreeN.succ TreeN.zero))))*((PE.var ((TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))*(PE.var TreeN.zero)) ((((PE.var TreeN.zero)*((PE.var ((TreeN.succ TreeN.zero)))*(PE.var ((TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var TreeN.zero)*((PE.var ((TreeN.succ TreeN.zero)))*(PE.var ((TreeN.succ (TreeN.succ TreeN.zero)))))))*((PE.var ((TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by decide +kernel
private theorem p3bb_factor_alg (N M I u w : QStar) : ((N*(I*(M*I)))*M*(u + -w))*N = (N*(M*I))*(N*(M*I))*(u + -w) :=
  polyCheck_sound (ρ := lookup [N,M,I,u,w]) p3bb_factor_cert

theorem p3bb_increment_factor (b : TreeN) (π : R248Word b) (n : TreeN) :
    p3fIncrementQ b π n = (p3bbProfileC b π * p3bbProfileC b π) * (inv (r249M (b+n)) + -inv (r249M (b+TreeN.succ n))) := by
  unfold p3fIncrementQ
  rw [p3b_lambda_difference]
  unfold p3bArityCoefficient p3bArityFactor p3bbProfileC
  exact p3bb_factor_alg _ _ _ _ _

theorem p3bb_inv_consecutive (a d : QStar) (ha : a ≠ 𝟘) (hd : d ≠ 𝟘) (he : d = 𝟙+a) :
    inv a + -inv d = inv a * inv d := by
  have hs : inv d + a*inv d = 𝟙 := by
    calc
      _ = (𝟙+a)*inv d := by rw [right_distrib,one_mul]
      _ = 𝟙 := by rw [← he,mul_inv_cancel' hd]
  apply TField.mul_left_cancel' ha
  rw [left_distrib,mul_inv_cancel' ha,mul_neg,← mul_assoc,mul_inv_cancel' ha,one_mul]
  rw [← hs,add_assoc,add_neg_cancel,add_zero]

theorem p3bb_arity_reciprocal_gap (d : TreeN) :
    inv (r249P d) + -inv (r249P (TreeN.succ d)) ≤ inv (r249M d) + -inv (r249P d) := by
  have hm : (𝟘 : QStar) < r249M d := TOField.natCast_pos (TreeN.zero_lt_succ d)
  have hq : (𝟘 : QStar) < r249P d := TOField.natCast_pos (TreeN.zero_lt_succ _)
  have hr : (𝟘 : QStar) < r249P (TreeN.succ d) := TOField.natCast_pos (TreeN.zero_lt_succ _)
  rw [p3bb_inv_consecutive _ _ (LocalStar.ne_zero_of_pos hq) (LocalStar.ne_zero_of_pos hr) rfl,
    p3bb_inv_consecutive _ _ (LocalStar.ne_zero_of_pos hm) (LocalStar.ne_zero_of_pos hq) rfl]
  rw [mul_comm (inv (r249M d))]
  apply TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.inv_pos hq))
  exact TOField.inv_le_inv hm (TOField.natCast_le (TreeN.le_trans (TreeN.le_succ (TreeN.succ d)) (TreeN.le_succ (TreeN.succ (TreeN.succ d)))))

private theorem p3bb_decay_alg_cert : polyCheck (((PE.var TreeN.zero)*(PE.var ((TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var ((TreeN.succ TreeN.zero)))*(PE.var ((TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) (((PE.var TreeN.zero)*((PE.var ((TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var ((TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(((PE.var TreeN.zero)+(-(PE.var ((TreeN.succ TreeN.zero)))))*(PE.var ((TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem p3bb_decay_alg (u v X Y : QStar) : u*X + -(v*Y) = u*(X + -Y) + (u + -v)*Y :=
  polyCheck_sound (ρ := lookup [u,v,X,Y]) p3bb_decay_alg_cert

theorem p3bb_decay_lipschitz (a d : TreeN) (had : TreeN.PathLE a d) (k : TreeN) :
    𝟘 ≤ omegaNoteDecay a k + -omegaNoteDecay d k ∧
    omegaNoteDecay a k + -omegaNoteDecay d k ≤ natCast k * (inv (omegaNoteArity a) + -inv (omegaNoteArity d)) := by
  let u := inv (omegaNoteArity a)
  let v := inv (omegaNoteArity d)
  have hu : (𝟘 : QStar) ≤ u := TOField.le_of_lt (TOField.inv_pos (omegaNoteArity_positive a))
  have huv : v ≤ u := TOField.inv_le_inv (omegaNoteArity_positive a) (TOField.natCast_le (TreeN.PathLE.succ_le _ _ had))
  have h1 : u ≤ 𝟙 := by
    have h := p3f_decay_le_one a TreeN.one
    change u * 𝟙 ≤ 𝟙 at h
    rw [mul_one] at h
    exact h
  have hgap := TOField.add_le_add_right (-v) huv
  rw [add_neg_cancel] at hgap
  induction k with
  | nil =>
    change (𝟘 : QStar) ≤ 𝟙 + -𝟙 ∧ 𝟙 + -𝟙 ≤ 𝟘 * (u + -v)
    rw [add_neg_cancel,zero_mul]
    exact ⟨TOField.le_refl _,TOField.le_refl _⟩
  | cons c k ih =>
    cases c
    let X := omegaNoteDecay a k
    let Y := omegaNoteDecay d k
    change 𝟘 ≤ u*X + -(v*Y) ∧ u*X + -(v*Y) ≤ (𝟙+natCast k)*(u + -v)
    have he : u*X + -(v*Y) = u*(X + -Y) + (u + -v)*Y := p3bb_decay_alg u v X Y
    rw [he]
    constructor
    · have h := TOField.add_le_add (TOField.mul_nonneg hu ih.1) (TOField.mul_nonneg hgap (omegaNoteDecay_nonneg d k))
      rw [zero_add] at h
      exact h
    · have hA := TOField.mul_le_mul_of_nonneg_right ih.1 h1
      rw [one_mul] at hA
      have hB := TOField.mul_le_mul_of_nonneg_left hgap (p3f_decay_le_one d k)
      rw [mul_one] at hB
      rw [show (𝟙+natCast k)*(u + -v) = natCast k*(u + -v)+(u + -v) from by rw [right_distrib,one_mul,add_comm]]
      exact TOField.add_le_add (TOField.le_trans hA ih.2) hB

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "C" => p3bbProfileC b (x::ρ)
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "s" => p3fUnitScale b (x::ρ)

theorem p3bb_stable_edge_profile (n : TreeN) (w : Word TreeN) (c : TreeN)
    (h : ∀ j, InL j (c::w) → TreeN.PathLT j (r248Arity (b+n))) :
    r164EdgeCoord o (Y n) (omegaDescend TreeN.zero t w,c) = r164EdgeCoord o L (omegaDescend TreeN.zero t w,c) +
      TreeR.ofQ (C * omegaNoteDecay (TreeN.succ (b+n)) (TreeN.succ (Word.depth w))) := by
  let v := ArityEmbedding.liftWord (r248Arity (b+n)) w (fun j hj => h j (Or.inr hj))
  let a : Child (r248Arity (b+n)) := ⟨c,h c (Or.inl rfl)⟩
  have hv : ArityEmbedding.wordOmega v = w := ArityEmbedding.wordOmega_liftWord _ _ _
  have hd : Word.depth v = Word.depth w := by
    exact (ArityEmbedding.depth_mapWord Child.idx v).symm.trans (congrArg Word.depth hv)
  have he := p3az_selected_edge_profile o b (b+n) (TreeN.le_add b n) (x::ρ) v a
  change r164EdgeCoord o (Y n) (omegaDescend TreeN.zero t (ArityEmbedding.wordOmega v),c) = _ at he
  have hv2 : ArityEmbedding.wordOmega (a::v) = c::w := congrArg (List.cons c) hv
  have hd2 : Word.depth (a::v) = TreeN.succ (Word.depth w) := congrArg TreeN.succ hd
  rw [hv2,hd2,hv,hd] at he
  rw [he,p3ba_limit_edge_profile,← TreeR.ofQ_add]
  apply congrArg TreeR.ofQ
  unfold p3bbProfileC
  change r249NormSq b (Word.depth (x::ρ)) *
    ((r248Input b w + r248Constant b (b+n) * omegaNoteDecay (TreeN.succ (b+n)) (Word.depth w)) +
      -(r248Input b (c::w) + r248Constant b (b+n) * omegaNoteDecay (TreeN.succ (b+n)) (TreeN.succ (Word.depth w)))) = _
  rw [neg_add,add_add_add_comm,p3az_weighted_decay_drop,left_distrib,← mul_assoc]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bbProfileC
#print axioms LocalStar.Rootless.p3bb_profileC_pos
#print axioms LocalStar.Rootless.p3bb_increment_factor
#print axioms LocalStar.Rootless.p3bb_inv_consecutive
#print axioms LocalStar.Rootless.p3bb_arity_reciprocal_gap
#print axioms LocalStar.Rootless.p3bb_decay_lipschitz
#print axioms LocalStar.Rootless.p3bb_stable_edge_profile
