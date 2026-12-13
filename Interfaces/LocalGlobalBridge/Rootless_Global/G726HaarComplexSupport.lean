import Rootless_Global.G708HaarAlgebraComplexClassification

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r187Commutator_common_kernel (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p)
    (ha : omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p)
    (hd : omegaHaarCompletion_reminimize p d U = omegaHaarCompletion_zero p) :
    omegaHaarCompletion_commutator p a d U = omegaHaarCompletion_zero p := by
  unfold omegaHaarCompletion_commutator
  rw [ha,hd,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem r187Complex_common_kernel (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (ha : omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p)
    (hd : omegaHaarCompletion_reminimize p d U = omegaHaarCompletion_zero p) :
    omegaHaarSpectralComplex p a d r U = omegaHaarCompletion_zero p := by
  unfold omegaHaarSpectralComplex
  rw [r187Commutator_common_kernel p a d U ha hd,omegaHaarCompletion_scale_zeroVector]

theorem r187Complex_omitted_edge (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero)
    (ha : r185OmitRegion e a) (hd : r185OmitRegion e d) :
    omegaHaarSpectralComplex p a d r (r163EdgeUnit p e) = omegaHaarCompletion_zero p :=
  r187Complex_common_kernel p a d r _ (r185Omitted_unit_zero p a e ha) (r185Omitted_unit_zero p d e hd)

theorem r187Complex_omitted_coordinate (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero)
    (ha : r185OmitRegion e a) (hd : r185OmitRegion e d) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (omegaHaarSpectralComplex p a d r U) = 𝟘 := by
  rw [omegaHaarSkewOperator_pair_right p _ (omegaHaarSpectralComplex_skew p a d r),
    r187Complex_omitted_edge p a d r e ha hd,omegaHaarCompletion_pair_zero_left,neg_zero]

theorem r187Complex_disjoint_region (p : OmegaNode TreeN.zero) (a d b : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (h1 : r185AnchorDisjoint a b) (h2 : r185AnchorDisjoint d b)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarSpectralComplex p a d r (omegaHaarCompletion_reminimize p b U) = omegaHaarCompletion_zero p :=
  r187Complex_common_kernel p a d r _ (omegaHaarCompletion_reminimize_disjoint_zero p a b U h1)
    (omegaHaarCompletion_reminimize_disjoint_zero p d b U h2)

theorem r187Complex_disjoint_pair (p : OmegaNode TreeN.zero) (a d b c : OmegaHaarAnchorIndex)
    (r s : TreeR QStar) (hab : r185AnchorDisjoint a b) (hac : r185AnchorDisjoint a c)
    (hdb : r185AnchorDisjoint d b) (hdc : r185AnchorDisjoint d c)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarSpectralComplex p a d r U) (omegaHaarSpectralComplex p b c s V) = 𝟘 := by
  have hzero (z : OmegaHaarAnchorIndex) (h1 : r185AnchorDisjoint z b) (h2 : r185AnchorDisjoint z c) :
      omegaHaarCompletion_reminimize p z (omegaHaarSpectralComplex p b c s V) = omegaHaarCompletion_zero p := by
    unfold omegaHaarSpectralComplex omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_disjoint_zero p z b _ h1,
      omegaHaarCompletion_reminimize_disjoint_zero p z c _ h2]
    rw [(omegaHaarCompletion_difference_zero_iff p (omegaHaarCompletion_zero p) (omegaHaarCompletion_zero p)).mpr rfl,omegaHaarCompletion_scale_zeroVector]
  rw [omegaHaarSpectralComplex_skew p a d r,
    r187Complex_common_kernel p a d r _ (hzero a hab hac) (hzero d hdb hdc),
    omegaHaarCompletion_pair_zero_right,neg_zero]

def r187ComplexSpec := OmegaHaarAnchorIndex × OmegaHaarAnchorIndex × TreeR QStar

def r187ComplexFamilyBound : List r187ComplexSpec → TreeN
  | [] => TreeN.zero
  | x :: xs => TreeN.maxN (r185ExprArityBound (r185SectorComplexExpr x.1 x.2.1 x.2.2)) (r187ComplexFamilyBound xs)

theorem r187ComplexFamilyBound_member (L : List r187ComplexSpec) (x : r187ComplexSpec) (hx : InL x L) :
    TreeN.PathLE (r185ExprArityBound (r185SectorComplexExpr x.1 x.2.1 x.2.2)) (r187ComplexFamilyBound L) := by
  induction L with
  | nil => exact hx.elim
  | cons y ys ih =>
    cases hx with
    | inl h =>
      cases h
      exact TreeN.le_maxN_left _ _
    | inr h => exact TreeN.le_trans (ih h) (TreeN.le_maxN_right _ _)

theorem r187FiniteComplexFamily_common_unit_kernel (p o : OmegaNode TreeN.zero) (L : List r187ComplexSpec) :
    ∃ U : OmegaHaarNamedEnergyCompletion p, omegaHaarCompletion_pair p U U = 𝟙 ∧
      ∀ x, InL x L → omegaHaarSpectralComplex p x.1 x.2.1 x.2.2 U = omegaHaarCompletion_zero p := by
  let n := r187ComplexFamilyBound L
  refine ⟨r163EdgeUnit p (o,n),r163EdgeUnit_pair_self p _,?_⟩
  intro x hx
  have h := r187ComplexFamilyBound_member L x hx
  change TreeN.PathLE (TreeN.maxN (TreeN.maxN (TreeN.succ (TreeN.succ x.1.b)) (TreeN.succ (TreeN.succ x.2.1.b)))
    (TreeN.maxN (TreeN.succ (TreeN.succ x.2.1.b)) (TreeN.succ (TreeN.succ x.1.b)))) n at h
  exact r187Complex_omitted_edge p x.1 x.2.1 x.2.2 (o,n)
    (r185Anchor_omit_largeLabel o x.1 n (TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_trans (TreeN.le_maxN_left _ _) h)))
    (r185Anchor_omit_largeLabel o x.2.1 n (TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_trans (TreeN.le_maxN_left _ _) h)))

end Rootless
end LocalStar
