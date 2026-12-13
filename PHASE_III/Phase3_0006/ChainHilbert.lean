import Phase3_0004.ChainGeometry
import ConsolidatedR85.HaarEnergyNorm
import Rootless_Global.G644HaarBivectorCoordinateBridge

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3f_pair_zero_of_strong_limit (p : OmegaNode TreeN.zero)
    (V : TreeN → OmegaHaarNamedEnergyCompletion p) (L Z : OmegaHaarNamedEnergyCompletion p)
    (hL : OmegaHaarCompletionConverges p V L)
    (hZ : ∀ n, omegaHaarCompletion_pair p Z (V n) = 𝟘) : omegaHaarCompletion_pair p Z L = 𝟘 := by
  obtain ⟨B,hB⟩ := TreeR.archimedean (omegaHaarCompletion_pair p Z Z)
  let C : QStar := natCast B
  have hC : (𝟘 : QStar) ≤ C := TOField.natCast_nonneg B
  have hZB : omegaHaarCompletion_pair p Z Z ≤ TreeR.ofQ C := TreeR.le_of_lt hB
  apply (omegaReal_square_eq_zero_iff _).1
  apply TreeR.le_antisymm _ (omegaReal_square_nonneg _)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let j := omegaCylinderTraceModulus C k
  obtain ⟨n,hn⟩ := (r73_haarConverges_iff_sqDist p V L).1 hL j
  let X := omegaHaarCompletion_difference p L (V n)
  have he : omegaHaarCompletion_pair p Z X = omegaHaarCompletion_pair p Z L := by
    unfold X
    rw [omegaHaarCompletion_pair_difference_right,hZ n,neg_zero,add_zero]
  have hc := r61C_haarPair_cauchySchwarz p Z X
  rw [he,omegaHaarCompletion_pair_self p X] at hc
  have hsmall : omegaHaarCompletion_energy p X ≤ TreeR.ofQ (eps (K := QStar) j) := hn n (TreeN.le_refl n)
  have h1 := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg p Z) hsmall
  have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)) hZB
  rw [mul_comm (TreeR.ofQ (eps j)) (omegaHaarCompletion_pair p Z Z),mul_comm (TreeR.ofQ (eps j)) (TreeR.ofQ C),← TreeR.ofQ_mul] at h2
  have h3 := omegaCylinderTraceModulus_bound C hC k j (TreeN.le_refl j)
  have h4 : eps (K := QStar) k * eps k ≤ eps k := by
    have hh := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
    rw [mul_one] at hh
    exact hh
  rw [zero_add]
  exact TreeR.le_trans hc (TreeR.le_trans h1 (TreeR.le_trans h2 (TreeR.ofQ_le_ofQ (TOField.le_trans h3 h4))))

theorem p3f_residual_pair_stage (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π))
      (p3dStage o b π n) = 𝟘 := by
  let Z := omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π)
  have hf := p3d_stage_fixed o b π n n (TreeN.le_refl n)
  calc
    _ = omegaHaarCompletion_pair o Z (p3dProjector o b π n (p3dStage o b π n)) := by rw [hf]
    _ = omegaHaarCompletion_pair o (p3dProjector o b π n Z) (p3dStage o b π n) := by
      exact (omegaHaarCompletion_reminimize_selfAdjoint o _ _ _).symm
    _ = _ := by rw [p3d_ancestor_residual_killed,omegaHaarCompletion_pair_zero_left]

theorem p3f_residual_pair_limit (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (r249Eta o b π) (p3cArityLimit o b π))
      (p3cArityLimit o b π) = 𝟘 :=
  p3f_pair_zero_of_strong_limit o (p3dStage o b π) _ _ (p3c_arity_limit_converges o b π) (p3f_residual_pair_stage o b π)

theorem p3f_tail_pair_stage (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n))
      (p3dStage o b π n) = 𝟘 := by
  let A := omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n)
  have hf := p3d_stage_fixed o b π n n (TreeN.le_refl n)
  calc
    _ = omegaHaarCompletion_pair o A (p3dProjector o b π n (p3dStage o b π n)) := by rw [hf]
    _ = omegaHaarCompletion_pair o (p3dProjector o b π n A) (p3dStage o b π n) := by
      exact (omegaHaarCompletion_reminimize_selfAdjoint o _ _ _).symm
    _ = _ := by rw [p3d_limit_tail_killed o b π n n (TreeN.le_refl n),omegaHaarCompletion_pair_zero_left]

theorem p3f_tail_pair_ancestor (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n))
      (r249Eta o b π) = TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n)) := by
  let U := r249Eta o b π
  let L := p3cArityLimit o b π
  let Y := p3dStage o b π n
  let X := omegaHaarCompletion_difference o L Y
  let Z := omegaHaarCompletion_difference o U L
  have hZL : omegaHaarCompletion_pair o Z L = 𝟘 := p3f_residual_pair_limit o b π
  have hZY : omegaHaarCompletion_pair o Z Y = 𝟘 := p3f_residual_pair_stage o b π n
  have hZX : omegaHaarCompletion_pair o X Z = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm o X Z]
    unfold X
    rw [omegaHaarCompletion_pair_difference_right,hZL,hZY,neg_zero,add_zero]
  have hXY : omegaHaarCompletion_pair o X Y = 𝟘 := p3f_tail_pair_stage o b π n
  have hXL : omegaHaarCompletion_pair o X L = omegaHaarCompletion_pair o X X := by
    change omegaHaarCompletion_pair o X L = omegaHaarCompletion_pair o X (omegaHaarCompletion_difference o L Y)
    rw [omegaHaarCompletion_pair_difference_right,hXY,neg_zero,add_zero]
  have hXU : omegaHaarCompletion_pair o X U = omegaHaarCompletion_pair o X L := by
    unfold Z at hZX
    rw [omegaHaarCompletion_pair_difference_right] at hZX
    exact CRing.eq_of_add_neg_eq_zero hZX
  change omegaHaarCompletion_pair o X U = _
  rw [hXU,hXL,omegaHaarCompletion_pair_self]
  exact p3c_arity_limit_exact_tail o b π n

def p3fIncrementQ (b : TreeN) (π : R248Word b) (n : TreeN) : QStar :=
  (r249Lambda b (b+TreeN.succ n) (Word.depth π) + -r249Lambda b (b+n) (Word.depth π))*r249NormSq b (Word.depth π)

theorem p3f_increment_pair_rational (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarCompletion_pair o (p3bPathIncrement o b π n) (p3bPathIncrement o b π n) = TreeR.ofQ (p3fIncrementQ b π n) := by
  rw [omegaHaarCompletion_pair_self]
  exact p3b_actual_path_increment_energy o b (b+n) (b+TreeN.succ n) π (TreeN.le_add b n)
    (TreeN.add_le_add_left b (TreeN.le_succ n))

theorem p3f_incrementQ_pos (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    (𝟘 : QStar) < p3fIncrementQ b (x::ρ) n := by
  unfold p3fIncrementQ
  have h := TOField.add_lt_add_right (-r249Lambda b (b+n) (Word.depth (x::ρ)))
    (p3b_lambda_strict_mono b (b+n) (b+TreeN.succ n) (TreeN.add_lt_add_left b (TreeN.lt_succ_self n)) x ρ)
  rw [add_neg_cancel] at h
  exact TOField.mul_pos h (r249C_norm_pos b x ρ)

def p3fSqrtName (c : CSeq QStar) : CSeq QStar :=
  mulSeq (constSeq (r84C_T (r84C_k c))) (r82C_sqrtSeq (mulSeq (constSeq (r84C_E (r84C_k c))) c))

theorem p3f_sqrt_name_class (c : CSeq QStar) : TreeR.mkR (p3fSqrtName c) = r84C_sqrtR (TreeR.mkR c) := by
  rw [r84C_sqrtR_mk]
  rfl

def p3fUnitScale (b : TreeN) (π : R248Word b) (n : TreeN) : TreeR QStar :=
  r84C_sqrtR (TreeR.ofQ (inv (p3fIncrementQ b π n)))

def p3fUnitIncrement (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_scale o (p3fUnitScale b π n) (p3bPathIncrement o b π n)

theorem p3f_unit_scale_certificate (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    (p3fUnitScale b (x::ρ) n * p3fUnitScale b (x::ρ) n)*TreeR.ofQ (p3fIncrementQ b (x::ρ) n) = 𝟙 := by
  unfold p3fUnitScale
  have h := p3f_incrementQ_pos b x ρ n
  rw [r84C_sqrtR_square _ (TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos h))),← TreeR.ofQ_mul,
    inv_mul_cancel' (LocalStar.ne_zero_of_pos h),TreeR.ofQ_one]

theorem p3f_unit_increment_self (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) n) (p3fUnitIncrement o b (x::ρ) n) = 𝟙 := by
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc,p3f_increment_pair_rational]
  exact p3f_unit_scale_certificate b x ρ n

theorem p3f_unit_increment_pair_zero (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : TreeN.PathLT n m) : omegaHaarCompletion_pair o (p3fUnitIncrement o b π n) (p3fUnitIncrement o b π m) = 𝟘 := by
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,p3b_path_increment_pair_zero o b π n m h,mul_zero,mul_zero]

theorem p3f_unit_increment_pair_distinct (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN)
    (h : n ≠ m) : omegaHaarCompletion_pair o (p3fUnitIncrement o b π n) (p3fUnitIncrement o b π m) = 𝟘 := by
  rcases TreeN.lt_or_eq_or_gt n m with hn | he | hm
  · exact p3f_unit_increment_pair_zero o b π n m hn
  · exact False.elim (h he)
  · rw [omegaHaarCompletion_pair_comm]
    exact p3f_unit_increment_pair_zero o b π m n hm

theorem p3f_unit_frame (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n m : TreeN)
    (h : TreeN.PathLT n m) : r170OrthonormalFrame o (p3fUnitIncrement o b (x::ρ) n) (p3fUnitIncrement o b (x::ρ) m) :=
  ⟨p3f_unit_increment_self o b x ρ n,p3f_unit_increment_self o b x ρ m,
    (omegaHaarCompletion_pair_comm o _ _).trans (p3f_unit_increment_pair_zero o b (x::ρ) n m h)⟩

def p3fIncrementName (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) : OmegaHaarNamedEnergyCauchy o :=
  omegaHaarNamedSum o (p3cArityNames o b π (TreeN.succ n)) (omegaHaarNamedNeg o (p3cArityNames o b π n))

theorem p3f_increment_name_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarNamedEnergy_class o (p3fIncrementName o b π n) = p3bPathIncrement o b π n := by
  unfold p3bPathIncrement omegaHaarCompletion_difference
  rw [← p3c_arity_names_class o b π (TreeN.succ n),← p3c_arity_names_class o b π n]
  rfl

def p3fUnitIncrementName (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) : OmegaHaarNamedEnergyCauchy o :=
  omegaHaarNamedScale o (p3fSqrtName (constSeq (inv (p3fIncrementQ b π n)))) (p3fIncrementName o b π n)

theorem p3f_unit_name_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarNamedEnergy_class o (p3fUnitIncrementName o b π n) = p3fUnitIncrement o b π n := by
  unfold p3fUnitIncrement p3fUnitScale
  rw [← p3f_increment_name_class,show TreeR.ofQ (inv (p3fIncrementQ b π n)) = TreeR.mkR (constSeq (inv (p3fIncrementQ b π n))) from rfl,← p3f_sqrt_name_class] <;> rfl

theorem p3f_unit_projector_fixed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN) (h : TreeN.PathLT m n) :
    p3dProjector o b π n (p3fUnitIncrement o b π m) = p3fUnitIncrement o b π m := by
  unfold p3fUnitIncrement
  change omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π) (omegaHaarCompletion_scale o _ _) = _
  rw [omegaHaarCompletion_reminimize_scale]
  change omegaHaarCompletion_scale o _ (p3dProjector o b π n (p3bPathIncrement o b π m)) = _
  rw [p3d_increment_fixed o b π n m h]

theorem p3f_unit_projector_killed (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n m : TreeN) (h : TreeN.PathLE n m) :
    p3dProjector o b π n (p3fUnitIncrement o b π m) = omegaHaarCompletion_zero o := by
  unfold p3fUnitIncrement
  change omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π) (omegaHaarCompletion_scale o _ _) = _
  rw [omegaHaarCompletion_reminimize_scale]
  change omegaHaarCompletion_scale o _ (p3dProjector o b π n (p3bPathIncrement o b π m)) = _
  rw [p3d_increment_killed o b π n m h,omegaHaarCompletion_scale_zeroVector]

def p3fFrame4 (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) : R175Frame o where
  a := p3fUnitIncrement o b (x::ρ) TreeN.zero
  b := p3fUnitIncrement o b (x::ρ) (TreeN.succ TreeN.zero)
  c := p3fUnitIncrement o b (x::ρ) (TreeN.succ (TreeN.succ TreeN.zero))
  d := p3fUnitIncrement o b (x::ρ) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
  ab := p3f_unit_frame o b x ρ _ _ (TreeN.lt_succ_self _)
  cd := p3f_unit_frame o b x ρ _ _ (TreeN.lt_succ_self _)
  ac := p3f_unit_increment_pair_zero o b (x::ρ) _ _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_succ _))
  ad := p3f_unit_increment_pair_zero o b (x::ρ) _ _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))
  bc := p3f_unit_increment_pair_zero o b (x::ρ) _ _ (TreeN.lt_succ_self _)
  bd := p3f_unit_increment_pair_zero o b (x::ρ) _ _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_succ _))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3f_pair_zero_of_strong_limit
#print axioms LocalStar.Rootless.p3f_residual_pair_stage
#print axioms LocalStar.Rootless.p3f_residual_pair_limit
#print axioms LocalStar.Rootless.p3f_tail_pair_stage
#print axioms LocalStar.Rootless.p3f_tail_pair_ancestor
#print axioms LocalStar.Rootless.p3fIncrementQ
#print axioms LocalStar.Rootless.p3f_increment_pair_rational
#print axioms LocalStar.Rootless.p3f_incrementQ_pos
#print axioms LocalStar.Rootless.p3fSqrtName
#print axioms LocalStar.Rootless.p3f_sqrt_name_class
#print axioms LocalStar.Rootless.p3fUnitScale
#print axioms LocalStar.Rootless.p3fUnitIncrement
#print axioms LocalStar.Rootless.p3f_unit_scale_certificate
#print axioms LocalStar.Rootless.p3f_unit_increment_self
#print axioms LocalStar.Rootless.p3f_unit_increment_pair_zero
#print axioms LocalStar.Rootless.p3f_unit_increment_pair_distinct
#print axioms LocalStar.Rootless.p3f_unit_frame
#print axioms LocalStar.Rootless.p3fIncrementName
#print axioms LocalStar.Rootless.p3f_increment_name_class
#print axioms LocalStar.Rootless.p3fUnitIncrementName
#print axioms LocalStar.Rootless.p3f_unit_name_class
#print axioms LocalStar.Rootless.p3f_unit_projector_fixed
#print axioms LocalStar.Rootless.p3f_unit_projector_killed
#print axioms LocalStar.Rootless.p3fFrame4
