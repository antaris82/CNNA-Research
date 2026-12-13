import Phase3_0001.MultiPair
import TreeAnalysis.DyadicPrecision

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3b_alg_factor_cert : polyCheck ((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) (((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by decide +kernel
private theorem p3b_alg_factor (N i M D j : QStar) : (N*(i*((M*i)*((D+(-M))*j)))) = ((N*(i*(M*i)))*((D*j)+(-(M*j)))) :=
  polyCheck_sound (ρ := lookup [N,i,M,D,j]) p3b_alg_factor_cert

private theorem p3b_alg_lam_diff_cert : polyCheck (((PE.var TreeN.zero)*(PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.var TreeN.zero)*(PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))))) (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem p3b_alg_lam_diff (C M u v : QStar) : ((C*(𝟙+(-(M*v))))+(-(C*(𝟙+(-(M*u)))))) = ((C*M)*(u+(-v))) :=
  polyCheck_sound (ρ := lookup [C,M,u,v]) p3b_alg_lam_diff_cert

private theorem p3b_alg_reorder_cert : polyCheck (((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ TreeN.zero))) (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem p3b_alg_reorder (C N u : QStar) : ((C*u)*N) = ((C*N)*u) :=
  polyCheck_sound (ρ := lookup [C,N,u]) p3b_alg_reorder_cert

def p3bArityFactor (b k : TreeN) : QStar :=
  r249NormSq b k * (inv (r249P b) * (r249M b * inv (r249P b)))

def p3bArityCoefficient (b k : TreeN) : QStar := p3bArityFactor b k * r249M b

theorem p3b_lambda_factor (b d k : TreeN) :
    r249Lambda b d k = p3bArityFactor b k * (𝟙 + -(r249M b * inv (r249M d))) := by
  have hdiff : natCast (K := QStar) (r248Arity d) + -natCast (r248Arity b) = r249M d + -r249M b :=
    polyCheck_sound (ρ := lookup [r249M b,r249M d]) r248C_cert_qmp2
  change r249NormSq b k * r248CEnergy b d = _
  rw [r249C_energy_regroup,hdiff]
  change r249NormSq b k * (inv (r249P b) * ((r249M b * inv (r249P b)) *
    ((r249M d + -r249M b) * inv (r249M d)))) = _
  rw [p3b_alg_factor, mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) d)] <;> rfl

theorem p3b_lambda_difference (b d f k : TreeN) :
    r249Lambda b f k + -r249Lambda b d k = p3bArityCoefficient b k *
      (inv (r249M d) + -inv (r249M f)) := by
  rw [p3b_lambda_factor b f k,p3b_lambda_factor b d k]
  exact p3b_alg_lam_diff _ _ _ _

theorem p3b_arity_coefficient_nonneg (b k : TreeN) : (𝟘 : QStar) ≤ p3bArityCoefficient b k := by
  unfold p3bArityCoefficient p3bArityFactor
  have hm := TOField.natCast_nonneg (K := QStar) (TreeN.succ b)
  have hi := TOField.le_of_lt (r249C_iP_pos b)
  exact TOField.mul_nonneg (TOField.mul_nonneg (r249C_norm_nonneg b k)
    (TOField.mul_nonneg hi (TOField.mul_nonneg hm hi))) hm

theorem p3b_arity_coefficient_pos (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    (𝟘 : QStar) < p3bArityCoefficient b (Word.depth (x::ρ)) := by
  unfold p3bArityCoefficient p3bArityFactor
  have hm := TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ b)
  have hi := r249C_iP_pos b
  exact TOField.mul_pos (TOField.mul_pos (r249C_norm_pos b x ρ)
    (TOField.mul_pos hi (TOField.mul_pos hm hi))) hm

theorem p3b_lambda_strict_mono (b d f : TreeN) (h : TreeN.PathLT d f)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    r249Lambda b d (Word.depth (x::ρ)) < r249Lambda b f (Word.depth (x::ρ)) := by
  have hlt : r249M d < r249M f := TOField.natCast_lt (TreeN.PathLT.succ_lt _ _ h)
  have hi := TOField.inv_lt_inv (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ d)) hlt
  have hd := TOField.add_lt_add_right (-inv (r249M f)) hi
  rw [add_neg_cancel] at hd
  have hp := TOField.mul_pos (p3b_arity_coefficient_pos b x ρ) hd
  rw [← p3b_lambda_difference b d f (Word.depth (x::ρ))] at hp
  have hh := TOField.add_lt_add_right (r249Lambda b d (Word.depth (x::ρ))) hp
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
  exact hh

theorem p3b_lambda_tail_bound (b d f k : TreeN) :
    r249Lambda b f k + -r249Lambda b d k ≤ p3bArityCoefficient b k * inv (r249M d) := by
  rw [p3b_lambda_difference]
  apply TOField.mul_le_mul_of_nonneg_left (p3b_arity_coefficient_nonneg b k)
  have h := TOField.add_le_add_left (inv (r249M d)) (TOField.neg_le_neg
    (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ f)))))
  rw [neg_zero,add_zero] at h
  exact h

def p3bPathProjection (o : OmegaNode TreeN.zero) (b d : TreeN) (π : R248Word b) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_reminimize o (r249Deep o b d π) (r249Eta o b π)

theorem p3b_actual_path_increment_energy (o : OmegaNode TreeN.zero) (b d f : TreeN) (π : R248Word b)
    (hd : TreeN.PathLE b d) (hn : TreeN.PathLE d f) :
    omegaHaarCompletion_energy o (omegaHaarCompletion_difference o (p3bPathProjection o b f π) (p3bPathProjection o b d π)) =
      TreeR.ofQ ((r249Lambda b f (Word.depth π) + -r249Lambda b d (Word.depth π))*r249NormSq b (Word.depth π)) := by
  unfold p3bPathProjection
  rw [p3_nested_mode_increment_energy o (r249Base o b) _ _ (p3_same_path_anchor_nested o b d f π hn) _ _ _
    (r249_eta_angleMode o b d hd π) (r249_eta_angleMode o b f (TreeN.le_trans hd hn) π),r249_eta_norm,
    ← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]

theorem p3b_actual_path_increment_pos (o : OmegaNode TreeN.zero) (b d f : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hd : TreeN.PathLE b d) (hn : TreeN.PathLT d f) :
    (𝟘 : TreeR QStar) < omegaHaarCompletion_energy o (omegaHaarCompletion_difference o
      (p3bPathProjection o b f (x::ρ)) (p3bPathProjection o b d (x::ρ))) := by
  rw [p3b_actual_path_increment_energy o b d f (x::ρ) hd (TreeN.le_of_lt hn),← TreeR.ofQ_zero]
  apply TreeR.ofQ_lt_ofQ
  have hl := TOField.add_lt_add_right (-r249Lambda b d (Word.depth (x::ρ))) (p3b_lambda_strict_mono b d f hn x ρ)
  rw [add_neg_cancel] at hl
  exact TOField.mul_pos hl (r249C_norm_pos b x ρ)

theorem p3b_actual_path_tail (o : OmegaNode TreeN.zero) (b d f : TreeN) (π : R248Word b)
    (hd : TreeN.PathLE b d) (hn : TreeN.PathLE d f) :
    omegaHaarCompletion_energy o (omegaHaarCompletion_difference o (p3bPathProjection o b f π) (p3bPathProjection o b d π)) ≤
      TreeR.ofQ ((p3bArityCoefficient b (Word.depth π)*r249NormSq b (Word.depth π))*inv (r249M d)) := by
  rw [p3b_actual_path_increment_energy o b d f π hd hn,
    ← p3b_alg_reorder (p3bArityCoefficient b (Word.depth π)) (r249NormSq b (Word.depth π)) (inv (r249M d))]
  exact TreeR.ofQ_le_ofQ (TOField.mul_le_mul_of_nonneg_right (r249C_norm_nonneg b (Word.depth π)) (p3b_lambda_tail_bound b d f (Word.depth π)))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bArityFactor
#print axioms LocalStar.Rootless.p3bArityCoefficient
#print axioms LocalStar.Rootless.p3b_lambda_factor
#print axioms LocalStar.Rootless.p3b_lambda_difference
#print axioms LocalStar.Rootless.p3b_arity_coefficient_nonneg
#print axioms LocalStar.Rootless.p3b_arity_coefficient_pos
#print axioms LocalStar.Rootless.p3b_lambda_strict_mono
#print axioms LocalStar.Rootless.p3b_lambda_tail_bound
#print axioms LocalStar.Rootless.p3bPathProjection
#print axioms LocalStar.Rootless.p3b_actual_path_increment_energy
#print axioms LocalStar.Rootless.p3b_actual_path_increment_pos
#print axioms LocalStar.Rootless.p3b_actual_path_tail
