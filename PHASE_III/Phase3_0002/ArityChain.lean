import Phase3_0002.Arity
import Phase3_0002.Independence
import ConsolidatedR73.HilbertBridges

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

def p3bPathIncrement (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_difference o (p3bPathProjection o b (b+TreeN.succ n) π) (p3bPathProjection o b (b+n) π)

theorem p3b_path_increment_pair_zero (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (n m : TreeN) (h : TreeN.PathLT n m) :
    omegaHaarCompletion_pair o (p3bPathIncrement o b π n) (p3bPathIncrement o b π m) = 𝟘 := by
  unfold p3bPathIncrement p3bPathProjection
  apply p3_nested_increment_orthogonal o
  · exact p3_same_path_anchor_nested o b _ _ π (TreeN.add_le_add_left b (TreeN.le_of_lt (TreeN.lt_succ_self n)))
  · exact p3_same_path_anchor_nested o b _ _ π (TreeN.add_le_add_left b (TreeN.succ_le_of_lt h))
  · exact p3_same_path_anchor_nested o b _ _ π (TreeN.add_le_add_left b (TreeN.le_of_lt (TreeN.lt_succ_self m)))

theorem p3b_path_increment_pair_pos (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    (𝟘 : TreeR QStar) < omegaHaarCompletion_pair o (p3bPathIncrement o b (x::ρ) n) (p3bPathIncrement o b (x::ρ) n) := by
  rw [omegaHaarCompletion_pair_self]
  exact p3b_actual_path_increment_pos o b (b+n) (b+TreeN.succ n) x ρ (TreeN.le_add b n)
    (TreeN.add_lt_add_left b (TreeN.lt_succ_self n))

theorem p3b_path_increments_independent (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (L : List TreeN) (hL : NodupL L) (c : TreeN → TreeR QStar)
    (hz : p3bFiniteLinearSum o L (p3bPathIncrement o b (x::ρ)) c = omegaHaarCompletion_zero o) :
    ∀ n, InL n L → c n = 𝟘 := by
  apply p3b_orthogonal_independent o L hL (p3bPathIncrement o b (x::ρ)) c _ _ hz
  · intro n m _ _ hne
    rcases TreeN.lt_or_eq_or_gt n m with h | h | h
    · exact p3b_path_increment_pair_zero o b (x::ρ) n m h
    · exact False.elim (hne h)
    · rw [omegaHaarCompletion_pair_comm]
      exact p3b_path_increment_pair_zero o b (x::ρ) m n h
  · intro n _
    exact p3b_path_increment_pair_pos o b x ρ n

def p3bArityModulus (b k t : TreeN) : TreeN :=
  TOField.archBound ((p3bArityCoefficient b k * r249NormSq b k)*inv (eps (K := QStar) t))

theorem p3b_arity_modulus_bound (b k t d : TreeN) (h : TreeN.PathLE (p3bArityModulus b k t) d) :
    (p3bArityCoefficient b k * r249NormSq b k)*inv (r249M d) ≤ eps (K := QStar) t := by
  let C := p3bArityCoefficient b k * r249NormSq b k
  let e := eps (K := QStar) t
  have he : (𝟘 : QStar) < e := eps_pos t
  have hd : (𝟘 : QStar) < r249M d := TOField.natCast_pos (TreeN.zero_lt_succ d)
  have h0 : C * inv e ≤ r249M d := by
    apply TOField.le_trans (TOField.le_archBound (C * inv e))
    apply TOField.natCast_le
    exact TreeN.le_trans h (TreeN.le_of_lt (TreeN.lt_succ_self d))
  have h1 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he) h0
  rw [mul_assoc C (inv e) e,inv_mul_cancel' (LocalStar.ne_zero_of_pos he),mul_one] at h1
  have h2 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hd)) h1
  rw [mul_comm (r249M d) e,mul_assoc e (r249M d) (inv (r249M d)),
    mul_inv_cancel' (LocalStar.ne_zero_of_pos hd),mul_one] at h2
  exact h2

theorem p3b_path_ordered_cauchy_bound (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (t d f : TreeN)
    (hd : TreeN.PathLE b d) (hn : TreeN.PathLE d f) (ht : TreeN.PathLE (p3bArityModulus b (Word.depth π) t) d) :
    omegaHaarCompletion_energy o (omegaHaarCompletion_difference o (p3bPathProjection o b f π) (p3bPathProjection o b d π)) ≤
      TreeR.ofQ (eps (K := QStar) t) :=
  TreeR.le_trans (p3b_actual_path_tail o b d f π hd hn) (TreeR.ofQ_le_ofQ (p3b_arity_modulus_bound b (Word.depth π) t d ht))

private theorem p3b_sqdist_symm (o : OmegaNode TreeN.zero) (X Y : OmegaHaarNamedEnergyCompletion o) :
    r73HaarSqDist o X Y = r73HaarSqDist o Y X := by
  unfold r73HaarSqDist
  have h : omegaHaarCompletion_difference o X Y = omegaHaarCompletion_scale o (-𝟙) (omegaHaarCompletion_difference o Y X) := by
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_right,neg_mul,one_mul,neg_add,neg_neg,add_comm]
  rw [h,omegaHaarCompletion_energy_scale,neg_mul_neg,one_mul,one_mul]


theorem p3b_path_arity_cauchy (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b (b+n) π))
      (p3bArityModulus b (Word.depth π)) := by
  apply (r73_haarCauchy_iff_sqDist o _ _).2
  intro t n m hn hm
  have hnd : TreeN.PathLE (p3bArityModulus b (Word.depth π) t) (b+n) := by
    apply TreeN.le_trans hn
    rw [TreeN.add_comm b n]
    exact TreeN.le_add n b
  have hmd : TreeN.PathLE (p3bArityModulus b (Word.depth π) t) (b+m) := by
    apply TreeN.le_trans hm
    rw [TreeN.add_comm b m]
    exact TreeN.le_add m b
  rcases TreeN.le_or_lt n m with h | h
  · rw [p3b_sqdist_symm]
    exact p3b_path_ordered_cauchy_bound o b π t (b+n) (b+m) (TreeN.le_add b n) (TreeN.add_le_add_left b h) hnd
  · exact p3b_path_ordered_cauchy_bound o b π t (b+m) (b+n) (TreeN.le_add b m) (TreeN.add_le_add_left b (TreeN.le_of_lt h)) hmd

theorem p3b_path_arity_cauchy_noMod (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    r73HaarCauchyNoMod o (fun n => p3bPathProjection o b (b+n) π) := by
  intro t
  exact ⟨p3bArityModulus b (Word.depth π) t, (r73_haarCauchy_iff_sqDist o _ _).1 (p3b_path_arity_cauchy o b π) t⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bPathIncrement
#print axioms LocalStar.Rootless.p3b_path_increment_pair_zero
#print axioms LocalStar.Rootless.p3b_path_increment_pair_pos
#print axioms LocalStar.Rootless.p3b_path_increments_independent
#print axioms LocalStar.Rootless.p3bArityModulus
#print axioms LocalStar.Rootless.p3b_arity_modulus_bound
#print axioms LocalStar.Rootless.p3b_path_ordered_cauchy_bound
#print axioms LocalStar.Rootless.p3b_path_arity_cauchy
#print axioms LocalStar.Rootless.p3b_path_arity_cauchy_noMod
