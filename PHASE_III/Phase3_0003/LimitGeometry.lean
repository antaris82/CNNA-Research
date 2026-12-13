import Phase3_0003.NamedProjectionLimit
import Rootless_Global.G0j53EnergyCauchyEdgewiseClosure

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3c_eventual_constant_converges (o : OmegaNode TreeN.zero) (V : TreeN → OmegaHaarNamedEnergyCompletion o)
    (L : OmegaHaarNamedEnergyCompletion o) (N : TreeN) (h : ∀ n, TreeN.PathLE N n → V n = L) :
    OmegaHaarCompletionConverges o V L := by
  apply (r73_haarConverges_iff_sqDist o V L).2
  intro k
  refine ⟨N,fun n hn => ?_⟩
  rw [h n hn]
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [omegaHaarCompletion_add_neg_cancel,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)

theorem p3c_arity_limit_projection (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarCompletion_reminimize o (r249Deep o b (b+n) π) (p3cArityLimit o b π) =
      p3bPathProjection o b (b+n) π := by
  let a := r249Deep o b (b+n) π
  let V := fun m => omegaHaarCompletion_reminimize o a (p3bPathProjection o b (b+m) π)
  have h := r73_reminimize_strongContinuous o a _ _ (p3c_arity_limit_converges o b π)
  apply omegaHaarCompletion_limit_unique o V _ _ h
  apply p3c_eventual_constant_converges o V _ n
  intro m hm
  unfold V p3bPathProjection
  exact omegaHaarCompletion_reminimize_nested_down o a (r249Deep o b (b+m) π)
    (p3_same_path_anchor_nested o b (b+n) (b+m) π (TreeN.add_le_add_left b hm)) (r249Eta o b π)

theorem p3c_limit_sqdist_bound (o : OmegaNode TreeN.zero) (V : TreeN → OmegaHaarNamedEnergyCompletion o)
    (L : OmegaHaarNamedEnergyCompletion o) (hL : OmegaHaarCompletionConverges o V L)
    (n N : TreeN) (B : TreeR QStar) (hB : ∀ m, TreeN.PathLE N m → r73HaarSqDist o (V m) (V n) ≤ B) :
    r73HaarSqDist o L (V n) ≤ B := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact o (omegaHaarCompletion_difference o L (V n))).2
  intro x hx
  obtain ⟨F,hF,rfl⟩ := hx
  rw [omegaHaarCompletion_difference_pinned]
  let W := fun m => omegaHaarNamedEnergyCompletion_pinned o (V m)
  let M := omegaHaarNamedEnergyCompletion_pinned o L
  have he := omegaPinnedRealStrongConverges_edgewise W M hL
  apply omegaConverges_le_of_eventual_bound _ _ B
    (omegaPinnedRealEdgewiseConverges_stageDifferenceEnergyOn W M he n F) N
  intro m hm
  have hb := (omegaHaarCompletion_energy_exact o (omegaHaarCompletion_difference o (V m) (V n))).1 _ ⟨F,hF,rfl⟩
  rw [omegaHaarCompletion_difference_pinned] at hb
  exact TreeR.le_trans hb (hB m hm)

theorem p3c_arity_limit_tail (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    r73HaarSqDist o (p3cArityLimit o b π) (p3bPathProjection o b (b+n) π) ≤
      TreeR.ofQ ((p3bArityCoefficient b (Word.depth π)*r249NormSq b (Word.depth π))*inv (r249M (b+n))) := by
  apply p3c_limit_sqdist_bound o (fun m => p3bPathProjection o b (b+m) π) _
    (p3c_arity_limit_converges o b π) n n
  intro m hm
  exact p3b_actual_path_tail o b (b+n) (b+m) π (TreeN.le_add b n) (TreeN.add_le_add_left b hm)

theorem p3c_arity_limit_not_stage (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    p3cArityLimit o b (x::ρ) ≠ p3bPathProjection o b (b+n) (x::ρ) := by
  intro h
  have he := p3c_arity_limit_projection o b (x::ρ) (TreeN.succ n)
  rw [h] at he
  have hs : omegaHaarCompletion_reminimize o (r249Deep o b (b+TreeN.succ n) (x::ρ))
      (p3bPathProjection o b (b+n) (x::ρ)) = p3bPathProjection o b (b+n) (x::ρ) :=
    omegaHaarCompletion_reminimize_nested_up o _ _
      (p3_same_path_anchor_nested o b _ _ (x::ρ) (TreeN.add_le_add_left b (TreeN.le_succ n))) _
  rw [hs] at he
  have hp := p3b_actual_path_increment_pos o b (b+n) (b+TreeN.succ n) x ρ (TreeN.le_add b n)
    (TreeN.add_lt_add_left b (TreeN.lt_succ_self n))
  rw [← he,omegaHaarCompletion_difference,omegaHaarCompletion_add_neg_cancel,
    ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right] at hp
  exact TreeR.lt_irrefl _ hp

theorem p3c_arity_limit_not_fixed (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    omegaHaarCompletion_reminimize o (r249Deep o b (b+n) (x::ρ)) (p3cArityLimit o b (x::ρ)) ≠
      p3cArityLimit o b (x::ρ) := by
  rw [p3c_arity_limit_projection]
  exact Ne.symm (p3c_arity_limit_not_stage o b x ρ n)


def p3cTailQ (b k d : TreeN) : QStar :=
  (p3bArityCoefficient b k * r249NormSq b k)*inv (r249M d)

theorem p3c_increment_tail_difference (o : OmegaNode TreeN.zero) (b d f : TreeN) (π : R248Word b)
    (hd : TreeN.PathLE b d) (hf : TreeN.PathLE d f) :
    r73HaarSqDist o (p3bPathProjection o b f π) (p3bPathProjection o b d π) =
      TreeR.ofQ (p3cTailQ b (Word.depth π) d) + -TreeR.ofQ (p3cTailQ b (Word.depth π) f) := by
  unfold r73HaarSqDist p3cTailQ
  rw [p3b_actual_path_increment_energy o b d f π hd hf,p3b_lambda_difference,
    left_distrib,mul_neg,right_distrib,neg_mul,
    mul_right_comm (p3bArityCoefficient b (Word.depth π)) (inv (r249M d)) (r249NormSq b (Word.depth π)),
    mul_right_comm (p3bArityCoefficient b (Word.depth π)) (inv (r249M f)) (r249NormSq b (Word.depth π)),
    TreeR.ofQ_add,TreeR.ofQ_neg]

theorem p3c_arity_limit_increment_le (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (n m : TreeN) (h : TreeN.PathLE n m) :
    r73HaarSqDist o (p3bPathProjection o b (b+m) π) (p3bPathProjection o b (b+n) π) ≤
      r73HaarSqDist o (p3cArityLimit o b π) (p3bPathProjection o b (b+n) π) := by
  have hp := r73_sqDist_reminimize_le o (r249Deep o b (b+m) π) (p3cArityLimit o b π) (p3bPathProjection o b (b+n) π)
  have hn : omegaHaarCompletion_reminimize o (r249Deep o b (b+m) π) (p3bPathProjection o b (b+n) π) = p3bPathProjection o b (b+n) π :=
    omegaHaarCompletion_reminimize_nested_up o _ _
      (p3_same_path_anchor_nested o b (b+n) (b+m) π (TreeN.add_le_add_left b h)) _
  rw [p3c_arity_limit_projection,hn] at hp
  exact hp

theorem p3c_arity_limit_exact_tail (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    r73HaarSqDist o (p3cArityLimit o b π) (p3bPathProjection o b (b+n) π) =
      TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n)) := by
  apply TreeR.le_antisymm (p3c_arity_limit_tail o b π n)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let m := TreeN.maxN n (p3bArityModulus b (Word.depth π) k)
  have hnm : TreeN.PathLE n m := TreeN.le_maxN_left _ _
  have hmod : TreeN.PathLE (p3bArityModulus b (Word.depth π) k) (b+m) := by
    apply TreeN.le_trans (TreeN.le_maxN_right n (p3bArityModulus b (Word.depth π) k))
    rw [TreeN.add_comm b m]
    exact TreeN.le_add m b
  have ht := p3c_arity_limit_increment_le o b π n m hnm
  rw [p3c_increment_tail_difference o b (b+n) (b+m) π (TreeN.le_add b n) (TreeN.add_le_add_left b hnm)] at ht
  have htail : TreeR.ofQ (p3cTailQ b (Word.depth π) (b+m)) ≤ TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.ofQ_le_ofQ (p3b_arity_modulus_bound b (Word.depth π) k (b+m) hmod)
  have hs := TreeR.add_le_add ht htail
  rw [LocalStar.sub_add_cancel'] at hs
  exact hs

theorem p3c_equal_arity_zero (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    p3bPathProjection o b b π = omegaHaarCompletion_zero o := by
  apply (omegaHaarCompletion_pair_definite o _).1
  unfold p3bPathProjection
  rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
    omegaHaarAngleMode_pair_projector o (r249Base o b) _ _ _ (r249_eta_angleMode o b b (TreeN.le_refl b) π)]
  have hl : r249Lambda b b (Word.depth π) = 𝟘 := by
    rw [p3b_lambda_factor,mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) b),add_neg_cancel,mul_zero]
  rw [hl,TreeR.ofQ_zero,zero_mul]

theorem p3c_arity_limit_energy (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    omegaHaarCompletion_energy o (p3cArityLimit o b π) = TreeR.ofQ (p3cTailQ b (Word.depth π) b) := by
  have h := p3c_arity_limit_exact_tail o b π TreeN.zero
  rw [TreeN.add_zero,p3c_equal_arity_zero] at h
  unfold r73HaarSqDist at h
  have he : omegaHaarCompletion_difference o (p3cArityLimit o b π) (omegaHaarCompletion_zero o) = p3cArityLimit o b π := by
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [he] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3c_eventual_constant_converges
#print axioms LocalStar.Rootless.p3c_arity_limit_projection
#print axioms LocalStar.Rootless.p3c_limit_sqdist_bound
#print axioms LocalStar.Rootless.p3c_arity_limit_tail
#print axioms LocalStar.Rootless.p3c_arity_limit_not_stage
#print axioms LocalStar.Rootless.p3c_arity_limit_not_fixed
#print axioms LocalStar.Rootless.p3cTailQ
#print axioms LocalStar.Rootless.p3c_increment_tail_difference
#print axioms LocalStar.Rootless.p3c_arity_limit_increment_le
#print axioms LocalStar.Rootless.p3c_arity_limit_exact_tail
#print axioms LocalStar.Rootless.p3c_equal_arity_zero
#print axioms LocalStar.Rootless.p3c_arity_limit_energy
