import Rootless_Global.G623HaarNonunaryHolonomyWitness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r170GainQ (fixed old new : TreeN) (k : QStar) : QStar :=
  inv k * (inv (r168ResidualWeightQ fixed new) *
    (r168WeightQ old + -(r168WeightQ old*(r168WeightQ new*r168WeightQ fixed))))

theorem r170GainQ_spec (fixed old new : TreeN) (k : QStar) (hk : k ≠ 𝟘) :
    k*r170GainQ fixed old new k = inv (r168ResidualWeightQ fixed new)*
      (r168WeightQ old + -(r168WeightQ old*(r168WeightQ new*r168WeightQ fixed))) := by
  unfold r170GainQ
  rw [← mul_assoc,mul_inv_cancel' hk,one_mul]

theorem r170GainQ_pos (fixed old new : TreeN) (k : QStar) (hfixed : TreeN.PathLT TreeN.zero fixed)
    (hold : TreeN.PathLT TreeN.zero old) (hnew : TreeN.PathLT TreeN.zero new) (hk : 𝟘 < k) :
    𝟘 < r170GainQ fixed old new k := by
  have hf := r168WeightQ_pos fixed hfixed
  have hle := mul_le_mul_of_nonneg_right (le_of_lt hf) (le_of_lt (r168WeightQ_lt_one new))
  rw [one_mul] at hle
  have hlt := lt_of_le_of_lt hle (r168WeightQ_lt_one fixed)
  have hp := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg hlt)
  rw [add_neg_cancel] at hp
  unfold r170GainQ
  apply mul_pos (inv_pos hk)
  apply mul_pos (inv_pos (r168ResidualWeightQ_pos fixed new hnew))
  have he : r168WeightQ old + -(r168WeightQ old*(r168WeightQ new*r168WeightQ fixed)) =
      r168WeightQ old*(𝟙 + -(r168WeightQ new*r168WeightQ fixed)) := by
    rw [left_distrib,mul_one,mul_neg]
  rw [he]
  exact mul_pos (r168WeightQ_pos old hold) hp

theorem r170MarkedResidual_scale (fixed old new : List TreeN) (k : QStar)
    (hk : (k*k)*r168ResidualWeightQ (countL fixed) (countL new) = r168ResidualWeightQ (countL fixed) (countL old)) :
    (TreeR.ofQ k*TreeR.ofQ k)*(((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal new)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal fixed)*(𝟙 + -r164MarkedShellReciprocal new)))) =
      (𝟙 + -r164MarkedShellReciprocal old)*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal fixed)*
        (𝟙 + -r164MarkedShellReciprocal old))) := by
  rw [r168MarkedResidual_real fixed new,r168MarkedResidual_real fixed old,← TreeR.ofQ_mul,← TreeR.ofQ_mul,hk]

theorem r170MarkedGain_real (fixed old new : List TreeN) (k : QStar) (hk : k ≠ 𝟘) :
    TreeR.ofQ k * TreeR.ofQ (r170GainQ (countL fixed) (countL old) (countL new) k) =
      r168MarkedResidualInverse fixed new * (((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal old) +
        -((𝟙 + -r164MarkedShellReciprocal old)*((𝟙 + -r164MarkedShellReciprocal new)*(𝟙 + -r164MarkedShellReciprocal fixed)))) := by
  unfold r168MarkedResidualInverse
  rw [r168MarkedWeight_real old,r168MarkedWeight_real new,r168MarkedWeight_real fixed]
  simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  exact congrArg TreeR.ofQ (r170GainQ_spec _ _ _ k hk)

theorem r170MarkedLeftChange_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hz : InL c es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hk : (k*k)*r168ResidualWeightQ (countL ds) (countL es)=r168ResidualWeightQ (countL ds) (countL cs))
    (x y i j : TreeR QStar) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    omegaHaarCompletion_pair p
      (r169LeftChange p v c cs ds es (TreeR.ofQ k) (r169Frame p (r165ShellMode p v c cs) B x y))
      (r169LeftChange p v c cs ds es (TreeR.ofQ k) (r169Frame p (r165ShellMode p v c cs) B i j)) =
      omegaHaarCompletion_pair p (r169Frame p (r165ShellMode p v c cs) B x y) (r169Frame p (r165ShellMode p v c cs) B i j) := by
  have h := r170MarkedResidual_scale ds cs es k hk
  rw [mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es),
    mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at h
  exact r169LeftChange_pair p v c cs ds es (TreeR.ofQ k) hc hd he hv hz hb hm h x y i j

theorem r170MarkedRightChange_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hk : (k*k)*r168ResidualWeightQ (countL cs) (countL es)=r168ResidualWeightQ (countL cs) (countL ds))
    (x y i j : TreeR QStar) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    omegaHaarCompletion_pair p
      (r169RightChange p v c cs ds es (TreeR.ofQ k) (r169Frame p A B x y))
      (r169RightChange p v c cs ds es (TreeR.ofQ k) (r169Frame p A B i j)) =
      omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B i j) := by
  exact r169RightChange_pair p v c cs ds es (TreeR.ofQ k) hc hd he hv hb hm (r170MarkedResidual_scale cs ds es k hk) x y i j

theorem r170MarkedGain_pos (fixed old new : List TreeN) (k : QStar)
    (hf : TreeN.PathLT TreeN.zero (countL fixed)) (ho : TreeN.PathLT TreeN.zero (countL old))
    (hn : TreeN.PathLT TreeN.zero (countL new)) (hk : 𝟘 < k) :
    𝟘 < TreeR.ofQ (r170GainQ (countL fixed) (countL old) (countL new) k) := by
  exact TreeR.ofQ_lt_ofQ (r170GainQ_pos _ _ _ k hf ho hn hk)

theorem r170MarkedLeftChange_factor (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hsub : ∀ i, InL i cs → InL i es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hk : 𝟘 < k) (x y : TreeR QStar) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
    let g := TreeR.ofQ (r170GainQ (countL ds) (countL cs) (countL es) k)
    r168DiagonalProjection p B Y (r168MarkedWeightInverse ds) (r168MarkedResidualInverse ds es) (r169Frame p B X x y) =
      r169LeftChange p v c cs ds es (TreeR.ofQ k) (r169Frame p B X x (g*y)) :=
  r169LeftChange_projectionFactor p v c cs ds es (TreeR.ofQ k) _ hc hd he hv hsub hb hm
    (r170MarkedGain_real ds cs es k (LocalStar.ne_zero_of_pos hk)) x y

theorem r170MarkedRightChange_factor (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN) (k : QStar)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hsub : ∀ i, InL i ds → InL i es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hk : 𝟘 < k) (x y : TreeR QStar) :
    let A := r165ShellMode p v c cs
    let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
    let g := TreeR.ofQ (r170GainQ (countL cs) (countL ds) (countL es) k)
    r168DiagonalProjection p A Y (r168MarkedWeightInverse cs) (r168MarkedResidualInverse cs es) (r169Frame p A X x y) =
      r169RightChange p v c cs ds es (TreeR.ofQ k) (r169Frame p A X x (g*y)) :=
  r169RightChange_projectionFactor p v c cs ds es (TreeR.ofQ k) _ hc hd he hv hsub hb hm
    (r170MarkedGain_real cs ds es k (LocalStar.ne_zero_of_pos hk)) x y

end Rootless
end LocalStar
