import Rootless_Global.G592HaarEdgeCoordinatePair
import Rootless_Global.G559HaarCommutatorSkew
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless

theorem run3StrictEnergyOfNe_iff_markov (p : OmegaNode TreeN.zero) :
    (∀ U : OmegaHaarNamedEnergyCompletion p, U ≠ omegaHaarCompletion_zero p →
      𝟘 < omegaHaarCompletion_pair p U U) ↔ TreeR.MarkovPrinciple := by
  constructor
  · intro h
    apply TreeR.markov_of_neImpliesApart (K := QStar)
    intro x hx
    let e : OmegaOrientedEdge TreeN.zero := (p, TreeN.zero)
    let E := r163EdgeUnit p e
    have he : omegaHaarCompletion_pair p E E = 𝟙 := r163EdgeUnit_pair_self p e
    have hne : omegaHaarCompletion_scale p x E ≠ omegaHaarCompletion_zero p := by
      intro hz
      have hc := congrArg (omegaHaarCompletion_pair p E) hz
      rw [omegaHaarCompletion_pair_scale_right, he, mul_one, omegaHaarCompletion_pair_zero_right] at hc
      exact hx hc
    have hpos := h _ hne
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right, he, mul_one] at hpos
    exact TreeR.apart_of_apart_mul_left (Or.inr hpos : TreeR.RApart (x * x) 𝟘)
  · intro hm U hu
    have he : omegaHaarCompletion_pair p U U ≠ 𝟘 :=
      fun hz => hu ((omegaHaarCompletion_pair_definite p U).mp hz)
    rcases TreeR.neImpliesApart_of_markov (K := QStar) hm _ he with hn | hp
    · exact ((TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p U)) hn).elim
    · exact hp

end LocalStar.Rootless

#check @LocalStar.Rootless.run3StrictEnergyOfNe_iff_markov
#print axioms LocalStar.Rootless.run3StrictEnergyOfNe_iff_markov
