import Phase3_0001.MultiPair
import TreeAnalysis.ApartnessStrength
import Rootless_Global.G593HaarFiniteEdgeProjection

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

def p3bFiniteLinearSum (p : OmegaNode TreeN.zero) {ι : Type} : List ι →
    (ι → OmegaHaarNamedEnergyCompletion p) → (ι → TreeR QStar) → OmegaHaarNamedEnergyCompletion p
  | [], _, _ => omegaHaarCompletion_zero p
  | i::L, V, c => omegaHaarCompletion_add p (omegaHaarCompletion_scale p (c i) (V i))
      (p3bFiniteLinearSum p L V c)

theorem p3b_finite_linear_sum_pair (p : OmegaNode TreeN.zero) {ι : Type}
    (L : List ι) (V : ι → OmegaHaarNamedEnergyCompletion p) (c : ι → TreeR QStar) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p X (p3bFiniteLinearSum p L V c) =
      SComplex.sumRL L (fun i => c i * omegaHaarCompletion_pair p X (V i)) := by
  induction L with
  | nil => exact omegaHaarCompletion_pair_zero_right p X
  | cons i L ih =>
    change omegaHaarCompletion_pair p X (omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p (c i) (V i)) (p3bFiniteLinearSum p L V c)) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ih] <;> rfl

theorem p3b_orthogonal_coefficient (p : OmegaNode TreeN.zero) {ι : Type} [DecidableEq ι]
    (L : List ι) (hL : NodupL L) (V : ι → OmegaHaarNamedEnergyCompletion p) (c : ι → TreeR QStar)
    (ho : ∀ i j, InL i L → InL j L → i ≠ j → omegaHaarCompletion_pair p (V i) (V j) = 𝟘)
    (i : ι) (hi : InL i L) :
    omegaHaarCompletion_pair p (V i) (p3bFiniteLinearSum p L V c) =
      c i * omegaHaarCompletion_pair p (V i) (V i) := by
  rw [p3b_finite_linear_sum_pair]
  calc
    _ = SComplex.sumRL L (fun j => TreeR.ofQ (pt i j) * (c j * omegaHaarCompletion_pair p (V i) (V i))) := by
      apply SComplex.sumRL_congr
      intro j hj
      by_cases h : j = i
      · subst j
        rw [pt_self,TreeR.ofQ_one,one_mul]
      · rw [pt_ne h,TreeR.ofQ_zero,zero_mul,ho i j hi hj (Ne.symm h),mul_zero]
    _ = _ := SComplex.sumRL_pt_mem hL hi _

theorem p3b_orthogonal_independent (p : OmegaNode TreeN.zero) {ι : Type} [DecidableEq ι]
    (L : List ι) (hL : NodupL L) (V : ι → OmegaHaarNamedEnergyCompletion p) (c : ι → TreeR QStar)
    (ho : ∀ i j, InL i L → InL j L → i ≠ j → omegaHaarCompletion_pair p (V i) (V j) = 𝟘)
    (hp : ∀ i, InL i L → (𝟘 : TreeR QStar) < omegaHaarCompletion_pair p (V i) (V i))
    (hz : p3bFiniteLinearSum p L V c = omegaHaarCompletion_zero p) :
    ∀ i, InL i L → c i = 𝟘 := by
  intro i hi
  have h := p3b_orthogonal_coefficient p L hL V c ho i hi
  rw [hz,omegaHaarCompletion_pair_zero_right,mul_comm (c i)] at h
  apply TreeR.eq_zero_of_mul_eq_zero_of_ne (x := omegaHaarCompletion_pair p (V i) (V i)) _ h.symm
  intro he
  have hpos := hp i hi
  rw [he] at hpos
  exact TreeR.lt_irrefl _ hpos

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bFiniteLinearSum
#print axioms LocalStar.Rootless.p3b_finite_linear_sum_pair
#print axioms LocalStar.Rootless.p3b_orthogonal_coefficient
#print axioms LocalStar.Rootless.p3b_orthogonal_independent
