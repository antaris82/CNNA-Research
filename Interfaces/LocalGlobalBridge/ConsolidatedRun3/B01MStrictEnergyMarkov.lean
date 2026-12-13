import TreeAnalysis.ApartnessStrength
import Rootless_Global.G592HaarEdgeCoordinatePair

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless

theorem run3StrictHaarDiagonal_iff_markov (p : OmegaNode TreeN.zero) :
    (∀ U : OmegaHaarNamedEnergyCompletion p,
      U ≠ omegaHaarCompletion_zero p → 𝟘 < omegaHaarCompletion_pair p U U) ↔
      TreeR.MarkovPrinciple := by
  constructor
  · intro strict
    apply (TreeR.neImpliesApart_iff_markov (K := QStar)).mp
    intro r hr
    let e : OmegaOrientedEdge TreeN.zero := (p, TreeN.zero)
    let u := r163EdgeUnit p e
    have unitPair : omegaHaarCompletion_pair p u u = 𝟙 := r163EdgeUnit_pair_self p e
    have hrU : omegaHaarCompletion_scale p r u ≠ omegaHaarCompletion_zero p := by
      intro hz
      have h := congrArg (fun X => omegaHaarCompletion_pair p X u) hz
      change omegaHaarCompletion_pair p (omegaHaarCompletion_scale p r u) u =
        omegaHaarCompletion_pair p (omegaHaarCompletion_zero p) u at h
      rw [omegaHaarCompletion_pair_scale_left, unitPair, mul_one,
        omegaHaarCompletion_pair_zero_left] at h
      exact hr h
    have hpos := strict (omegaHaarCompletion_scale p r u) hrU
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      unitPair, mul_one] at hpos
    exact TreeR.apart_of_apart_mul_left (Or.inr hpos : TreeR.RApart (r * r) 𝟘)
  · intro hM U hU
    have hne : omegaHaarCompletion_pair p U U ≠ 𝟘 :=
      fun h => hU ((omegaHaarCompletion_pair_definite p U).mp h)
    have hap := (TreeR.neImpliesApart_iff_markov (K := QStar)).mpr hM
      (omegaHaarCompletion_pair p U U) hne
    exact hap.resolve_left (TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p U))

end LocalStar.Rootless

#check @LocalStar.Rootless.run3StrictHaarDiagonal_iff_markov
#print axioms LocalStar.Rootless.run3StrictHaarDiagonal_iff_markov
