import Rootless_Global.G706HaarRegionalBoundaryObstruction
import Rootless_Global.G571HaarComplexSpectralFiber
import Rootless_Global.G590HaarConcreteNormalizerBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r185ExprArityBound : R181ResponseExpr → TreeN
  | .unit => TreeN.zero
  | .sector a => TreeN.succ (TreeN.succ a.b)
  | .sum X Y => TreeN.maxN (r185ExprArityBound X) (r185ExprArityBound Y)
  | .scale _ X => r185ExprArityBound X
  | .product X Y => TreeN.maxN (r185ExprArityBound X) (r185ExprArityBound Y)

theorem r185Anchor_omit_largeLabel (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (c : TreeN)
    (h : TreeN.PathLE (TreeN.succ (TreeN.succ a.b)) c) : r185OmitRegion (o,c) a := by
  intro n hn
  obtain ⟨w,j,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero a.root _ n _ hn
  have hc : j.idx = c := (congrArg Prod.snd he).symm
  exact TreeN.not_lt_of_le h (hc ▸ j.lt)

theorem r185Expr_omit_largeLabel (o : OmegaNode TreeN.zero) (X : R181ResponseExpr) (c : TreeN)
    (h : TreeN.PathLE (r185ExprArityBound X) c) : r185RegionExpr (r185OmitRegion (o,c)) X := by
  induction X with
  | unit => trivial
  | sector a => exact r185Anchor_omit_largeLabel o a c h
  | sum X Y hx hy =>
    exact ⟨hx (TreeN.le_trans (TreeN.le_maxN_left _ _) h),hy (TreeN.le_trans (TreeN.le_maxN_right _ _) h)⟩
  | scale r X hx => exact hx h
  | product X Y hx hy =>
    exact ⟨hx (TreeN.le_trans (TreeN.le_maxN_left _ _) h),hy (TreeN.le_trans (TreeN.le_maxN_right _ _) h)⟩

theorem r185Expr_real_eigenline (p o : OmegaNode TreeN.zero) (X : R181ResponseExpr) :
    ∃ s : TreeR QStar, r181ResponseEval p X (r163EdgeUnit p (o,r185ExprArityBound X)) =
      omegaHaarCompletion_scale p s (r163EdgeUnit p (o,r185ExprArityBound X)) :=
  r185RegionExpr_scalar_on p (r185OmitRegion (o,r185ExprArityBound X)) _
    (fun a ha => r185Omitted_unit_zero p a _ ha) X (r185Expr_omit_largeLabel o X _ (TreeN.le_refl _))

theorem r185Real_negOne_not_square (s : TreeR QStar) : s*s ≠ -𝟙 := by
  intro h
  have hs := omegaReal_square_nonneg s
  rw [h] at hs
  have hq := TOField.neg_lt_neg (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)
  rw [neg_zero] at hq
  have hn := TreeR.ofQ_lt_ofQ hq
  rw [TreeR.ofQ_neg,TreeR.ofQ_one,TreeR.ofQ_zero] at hn
  exact TreeR.not_lt_of_le hs hn

theorem r185Expr_no_global_complex (p o : OmegaNode TreeN.zero) (X : R181ResponseExpr) :
    ∃ U : OmegaHaarNamedEnergyCompletion p, r181ResponseEval p X (r181ResponseEval p X U) ≠ omegaHaarCompletion_neg p U := by
  let U := r163EdgeUnit p (o,r185ExprArityBound X)
  obtain ⟨s,hs⟩ := r185Expr_real_eigenline p o X
  change r181ResponseEval p X U = omegaHaarCompletion_scale p s U at hs
  refine ⟨U,?_⟩
  intro h
  rw [hs,r181ResponseEval_scale,hs,omegaHaarCompletion_scale_mul] at h
  have hh := congrArg (omegaHaarCompletion_pair p U) h
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,show omegaHaarCompletion_pair p U U = 𝟙 from r163EdgeUnit_pair_self p _,mul_one] at hh
  exact r185Real_negOne_not_square s hh

theorem r185Expr_square_gap (p o : OmegaNode TreeN.zero) (X : R181ResponseExpr) :
    ∃ U : OmegaHaarNamedEnergyCompletion p, omegaHaarCompletion_pair p U U = 𝟙 ∧
      (𝟙 : TreeR QStar) ≤ omegaHaarCompletion_pair p U
        (omegaHaarCompletion_add p (r181ResponseEval p X (r181ResponseEval p X U)) U) := by
  let U := r163EdgeUnit p (o,r185ExprArityBound X)
  obtain ⟨s,hs⟩ := r185Expr_real_eigenline p o X
  change r181ResponseEval p X U = omegaHaarCompletion_scale p s U at hs
  have hu : omegaHaarCompletion_pair p U U = 𝟙 := r163EdgeUnit_pair_self p _
  refine ⟨U,hu,?_⟩
  rw [hs,r181ResponseEval_scale,hs,omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,hu,mul_one]
  have h := TreeR.add_le_add_right (𝟙 : TreeR QStar) (omegaReal_square_nonneg s)
  rw [zero_add] at h
  exact h

theorem r185Algebra_no_global_complex (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    ∃ U : OmegaHaarNamedEnergyCompletion p, r181AlgebraRep p A (r181AlgebraRep p A U) ≠ omegaHaarCompletion_neg p U := by
  induction A using Quot.inductionOn with
  | _ X => exact r185Expr_no_global_complex p p X

def r185SectorComplexExpr (a d : OmegaHaarAnchorIndex) (r : TreeR QStar) : R181ResponseExpr :=
  .scale r (.sum (.product (.sector a) (.sector d)) (.scale (-𝟙) (.product (.sector d) (.sector a))))

theorem r185SectorComplexExpr_eval (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (r : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) : r181ResponseEval p (r185SectorComplexExpr a d r) U = omegaHaarSpectralComplex p a d r U := by
  change omegaHaarCompletion_scale p r (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))
    (omegaHaarCompletion_scale p (-𝟙) (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U)))) = _
  unfold omegaHaarSpectralComplex omegaHaarCompletion_commutator omegaHaarCompletion_difference
  have hz (V : OmegaHaarNamedEnergyCompletion p) : omegaHaarCompletion_scale p (-𝟙) V = omegaHaarCompletion_neg p V := by
    apply omegaHaarCompletion_pair_ext p
    intro C
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]
  rw [hz] <;> rfl

theorem r185SectorComplexExpr_local (R : R185Region) (a d : OmegaHaarAnchorIndex) (r : TreeR QStar) (ha : R a) (hd : R d) :
    r185RegionExpr R (r185SectorComplexExpr a d r) := ⟨⟨ha,hd⟩,⟨hd,ha⟩⟩

theorem r185SectorComplex_not_commutant (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (r l : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) (hU : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (hne : U ≠ omegaHaarCompletion_zero p) :
    ¬ R181SectorCommutant p (omegaHaarSpectralComplex p a d r) := by
  intro h
  have he := h a U
  rw [hU.1,omegaHaarSpectralComplex_mode_transverse p a d r l U hU] at he
  have hh := omegaHaarSpectralComplex_pair_isometry p a d r U U (omegaHaarSpectralComplex_square p a d r l U hU hr)
  rw [he,omegaHaarCompletion_pair_zero_right] at hh
  exact hne ((omegaHaarCompletion_pair_definite p U).mp hh.symm)

end Rootless
end LocalStar
