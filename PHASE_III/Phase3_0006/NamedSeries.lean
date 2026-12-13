import Phase3_0006.ChainHilbert
import Phase3_0002.Independence

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3fNamedLinearSum (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) : List TreeN →
    (TreeN → CSeq QStar) → OmegaHaarNamedEnergyCauchy o
  | [], _ => p3cEtaName o b []
  | i::L, c => omegaHaarNamedSum o (omegaHaarNamedScale o (c i) (p3fUnitIncrementName o b π i))
      (p3fNamedLinearSum o b π L c)

theorem p3f_named_linear_sum_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (L : List TreeN) (c : TreeN → CSeq QStar) :
    omegaHaarNamedEnergy_class o (p3fNamedLinearSum o b π L c) =
      p3bFiniteLinearSum o L (p3fUnitIncrement o b π) (fun i => TreeR.mkR (c i)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change omegaHaarCompletion_add o
      (omegaHaarCompletion_scale o (TreeR.mkR (c i)) (omegaHaarNamedEnergy_class o (p3fUnitIncrementName o b π i)))
      (omegaHaarNamedEnergy_class o (p3fNamedLinearSum o b π L c)) = _
    rw [p3f_unit_name_class,ih] <;> rfl

theorem p3f_named_series_complete (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (F : TreeN → List TreeN) (c : TreeN → CSeq QStar) (μ : TreeN → TreeN)
    (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned o
      (p3bFiniteLinearSum o (F n) (p3fUnitIncrement o b π) (fun i => TreeR.mkR (c i)))) μ) :
    ∃ L : OmegaHaarNamedEnergyCompletion o, OmegaHaarCompletionConverges o
      (fun n => p3bFiniteLinearSum o (F n) (p3fUnitIncrement o b π) (fun i => TreeR.mkR (c i))) L :=
  omegaHaarCompletion_complete_of_named o _ μ h (fun n => p3fNamedLinearSum o b π (F n) c)
    (fun n => p3f_named_linear_sum_class o b π (F n) c)

theorem p3f_unit_coefficient (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (L : List TreeN) (hL : NodupL L) (c : TreeN → TreeR QStar) (i : TreeN) (hi : InL i L) :
    omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i)
      (p3bFiniteLinearSum o L (p3fUnitIncrement o b (x::ρ)) c) = c i := by
  rw [p3b_orthogonal_coefficient o L hL _ c (fun j k _ _ h => p3f_unit_increment_pair_distinct o b (x::ρ) j k h) i hi,
    p3f_unit_increment_self,mul_one]


theorem p3f_unit_sum_pair (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (L : List TreeN) (hL : NodupL L) (c d : TreeN → TreeR QStar) :
    omegaHaarCompletion_pair o (p3bFiniteLinearSum o L (p3fUnitIncrement o b (x::ρ)) c)
      (p3bFiniteLinearSum o L (p3fUnitIncrement o b (x::ρ)) d) = SComplex.sumRL L (fun i => d i * c i) := by
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro i hi
  rw [omegaHaarCompletion_pair_comm o (p3bFiniteLinearSum o L (p3fUnitIncrement o b (x::ρ)) c)
    (p3fUnitIncrement o b (x::ρ) i),p3f_unit_coefficient o b x ρ L hL c i hi]

theorem p3f_unit_sum_energy (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (L : List TreeN) (hL : NodupL L) (c : TreeN → TreeR QStar) :
    omegaHaarCompletion_energy o (p3bFiniteLinearSum o L (p3fUnitIncrement o b (x::ρ)) c) = SComplex.sumRL L (fun i => c i * c i) := by
  rw [← omegaHaarCompletion_pair_self]
  exact p3f_unit_sum_pair o b x ρ L hL c c

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3fNamedLinearSum
#print axioms LocalStar.Rootless.p3f_named_linear_sum_class
#print axioms LocalStar.Rootless.p3f_named_series_complete
#print axioms LocalStar.Rootless.p3f_unit_coefficient
#print axioms LocalStar.Rootless.p3f_unit_sum_pair
#print axioms LocalStar.Rootless.p3f_unit_sum_energy
