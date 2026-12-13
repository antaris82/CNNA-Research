import Phase3_0007.PairedSeries
import Phase3_0006.ProfileLimit
set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3h_sum_neg (o : OmegaNode TreeN.zero) {ι : Type} (F : List ι)
    (V : ι → R174Vector o) (c : ι → TreeR QStar) :
    p3bFiniteLinearSum o F V (fun i => -c i) = omegaHaarCompletion_neg o (p3bFiniteLinearSum o F V c) := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_neg_right,p3b_finite_linear_sum_pair,← SComplex.sumRL_neg]
  apply SComplex.sumRL_congr
  intro i hi
  exact neg_mul _ _

theorem p3h_sum_add (o : OmegaNode TreeN.zero) {ι : Type} (F : List ι)
    (V : ι → R174Vector o) (c d : ι → TreeR QStar) :
    p3bFiniteLinearSum o F V (fun i => c i+d i) =
      omegaHaarCompletion_add o (p3bFiniteLinearSum o F V c) (p3bFiniteLinearSum o F V d) := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_add_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,← SComplex.sumRL_add]
  apply SComplex.sumRL_congr
  intro i hi
  exact right_distrib _ _ _

theorem p3h_sum_scale (o : OmegaNode TreeN.zero) {ι : Type} (F : List ι)
    (V : ι → R174Vector o) (c : ι → TreeR QStar) (r : TreeR QStar) :
    p3bFiniteLinearSum o F V (fun i => r*c i) = omegaHaarCompletion_scale o r (p3bFiniteLinearSum o F V c) := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr
  intro i hi
  exact mul_assoc _ _ _

theorem p3h_energy_add_bound (o : OmegaNode TreeN.zero) (A B : R174Vector o) :
    omegaHaarCompletion_energy o (omegaHaarCompletion_add o A B) ≤
      omegaRealTwo * omegaHaarCompletion_energy o A + omegaRealTwo * omegaHaarCompletion_energy o B := by
  apply (omegaHaarCompletion_energy_exact o _).2
  intro z hz
  obtain ⟨F,hF,rfl⟩ := hz
  rw [omegaHaarCompletion_add_pinned]
  change omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyCompletion_pinned o A).potential v +
    (omegaHaarNamedEnergyCompletion_pinned o B).potential v) F ≤ _
  exact TreeR.le_trans (omegaRealEnergyOn_triangle _ _ F) (TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ((omegaHaarCompletion_energy_exact o A).1 _ ⟨F,hF,rfl⟩))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ((omegaHaarCompletion_energy_exact o B).1 _ ⟨F,hF,rfl⟩)))

theorem p3h_sqdist_add_bound (o : OmegaNode TreeN.zero) (A B C D : R174Vector o) :
    r73HaarSqDist o (omegaHaarCompletion_add o A C) (omegaHaarCompletion_add o B D) ≤
      omegaRealTwo * r73HaarSqDist o A B + omegaRealTwo * r73HaarSqDist o C D := by
  have he : omegaHaarCompletion_difference o (omegaHaarCompletion_add o A C) (omegaHaarCompletion_add o B D) =
      omegaHaarCompletion_add o (omegaHaarCompletion_difference o A B) (omegaHaarCompletion_difference o C D) := by
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    exact (LocalStar.sub_add_sub_comm _ _ _ _).symm
  unfold r73HaarSqDist
  rw [he]
  exact p3h_energy_add_bound o _ _

theorem p3h_sqdist_scale (o : OmegaNode TreeN.zero) (r : TreeR QStar) (A B : R174Vector o) :
    r73HaarSqDist o (omegaHaarCompletion_scale o r A) (omegaHaarCompletion_scale o r B) = (r*r)*r73HaarSqDist o A B := by
  have he : omegaHaarCompletion_difference o (omegaHaarCompletion_scale o r A) (omegaHaarCompletion_scale o r B) =
      omegaHaarCompletion_scale o r (omegaHaarCompletion_difference o A B) := by
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
  unfold r73HaarSqDist
  rw [he,omegaHaarCompletion_energy_scale]

theorem p3h_partial_neg (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (c : TreeN → TreeR QStar) (n : TreeN) :
    p3gPartial o b π (fun i => -c i) n = omegaHaarCompletion_neg o (p3gPartial o b π c n) :=
  p3h_sum_neg o _ _ _

theorem p3h_partial_add (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (c d : TreeN → TreeR QStar) (n : TreeN) :
    p3gPartial o b π (fun i => c i+d i) n = omegaHaarCompletion_add o (p3gPartial o b π c n) (p3gPartial o b π d n) :=
  p3h_sum_add o _ _ _ _

theorem p3h_partial_scale (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (c : TreeN → TreeR QStar) (r : TreeR QStar) (n : TreeN) :
    p3gPartial o b π (fun i => r*c i) n = omegaHaarCompletion_scale o r (p3gPartial o b π c n) :=
  p3h_sum_scale o _ _ _ _

theorem p3h_limit_neg (o : OmegaNode TreeN.zero) (A B : TreeN → R174Vector o) (L M : R174Vector o)
    (hL : OmegaHaarCompletionConverges o A L) (hM : OmegaHaarCompletionConverges o B M)
    (h : ∀ n, B n = omegaHaarCompletion_neg o (A n)) : M = omegaHaarCompletion_neg o L := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  apply omegaPinnedReal_ext
  intro v
  have h1 := p3f_strong_potential_converges _ _ hM v
  have h2 := TreeR.converges_neg (p3f_strong_potential_converges _ _ hL v)
  have he : (fun n => (omegaHaarNamedEnergyCompletion_pinned o (B n)).potential v) =
      fun n => -(omegaHaarNamedEnergyCompletion_pinned o (A n)).potential v := by
    funext n
    rw [h n,omegaHaarCompletion_neg_pinned] <;> rfl
  rw [he] at h1
  rw [omegaHaarCompletion_neg_pinned]
  exact TreeR.limit_unique h1 h2

theorem p3h_limit_add (o : OmegaNode TreeN.zero) (A B C : TreeN → R174Vector o) (L M W : R174Vector o)
    (hL : OmegaHaarCompletionConverges o A L) (hM : OmegaHaarCompletionConverges o B M)
    (hW : OmegaHaarCompletionConverges o C W) (h : ∀ n, C n = omegaHaarCompletion_add o (A n) (B n)) :
    W = omegaHaarCompletion_add o L M := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  apply omegaPinnedReal_ext
  intro v
  have h1 := p3f_strong_potential_converges _ _ hW v
  have h2 := TreeR.converges_add (p3f_strong_potential_converges _ _ hL v) (p3f_strong_potential_converges _ _ hM v)
  have he : (fun n => (omegaHaarNamedEnergyCompletion_pinned o (C n)).potential v) =
      fun n => (omegaHaarNamedEnergyCompletion_pinned o (A n)).potential v + (omegaHaarNamedEnergyCompletion_pinned o (B n)).potential v := by
    funext n
    rw [h n,omegaHaarCompletion_add_pinned] <;> rfl
  rw [he] at h1
  rw [omegaHaarCompletion_add_pinned]
  exact TreeR.limit_unique h1 h2

theorem p3h_limit_scale (o : OmegaNode TreeN.zero) (r : TreeR QStar) (A B : TreeN → R174Vector o) (L M : R174Vector o)
    (hL : OmegaHaarCompletionConverges o A L) (hM : OmegaHaarCompletionConverges o B M)
    (h : ∀ n, B n = omegaHaarCompletion_scale o r (A n)) : M = omegaHaarCompletion_scale o r L := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  apply omegaPinnedReal_ext
  intro v
  have h1 := p3f_strong_potential_converges _ _ hM v
  have h2 := TreeR.converges_mul (omegaRealConverges_constant r) (p3f_strong_potential_converges _ _ hL v)
  have he : (fun n => (omegaHaarNamedEnergyCompletion_pinned o (B n)).potential v) =
      fun n => r*(omegaHaarNamedEnergyCompletion_pinned o (A n)).potential v := by
    funext n
    rw [h n,omegaHaarCompletion_scale_pinned] <;> rfl
  rw [he] at h1
  rw [omegaHaarCompletion_scale_pinned]
  exact TreeR.limit_unique h1 h2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3h_sum_neg
#print axioms LocalStar.Rootless.p3h_sum_add
#print axioms LocalStar.Rootless.p3h_sum_scale
#print axioms LocalStar.Rootless.p3h_energy_add_bound
#print axioms LocalStar.Rootless.p3h_sqdist_add_bound
#print axioms LocalStar.Rootless.p3h_sqdist_scale
#print axioms LocalStar.Rootless.p3h_partial_neg
#print axioms LocalStar.Rootless.p3h_partial_add
#print axioms LocalStar.Rootless.p3h_partial_scale
#print axioms LocalStar.Rootless.p3h_limit_neg
#print axioms LocalStar.Rootless.p3h_limit_add
#print axioms LocalStar.Rootless.p3h_limit_scale
