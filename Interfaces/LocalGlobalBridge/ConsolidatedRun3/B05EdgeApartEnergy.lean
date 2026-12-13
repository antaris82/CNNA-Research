import Rootless_Global.G593HaarFiniteEdgeProjection
import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

theorem run3EnergyPositive_of_edgeApart (p : OmegaNode TreeN.zero)
    (U : OmegaHaarNamedEnergyCompletion p)
    (h : ∃ e : OmegaOrientedEdge TreeN.zero, TreeR.RApart (r164EdgeCoord p U e) 𝟘) :
    𝟘 < omegaHaarCompletion_pair p U U := by
  obtain ⟨e, he⟩ := h
  rw [r164EdgeCoord_drop] at he
  let V := (omegaHaarNamedEnergyCompletion_pinned p U).potential
  have hs : TreeR.RApart (omegaRealEdgeCost V e) 𝟘 := TreeR.apart_mul he he
  have hp : 𝟘 < omegaRealEdgeCost V e := by
    rcases hs with hn | hp
    · exact ((TreeR.not_lt_of_le (omegaRealEdgeCost_nonneg V e)) hn).elim
    · exact hp
  have hnd : NodupL [e] := ⟨(fun hz => hz.elim), trivial⟩
  have hb := (omegaHaarCompletion_energy_exact p U).1 (omegaRealEnergyOn V [e]) ⟨[e], hnd, rfl⟩
  rw [omegaRealEnergyOn_singleton] at hb
  rw [omegaHaarCompletion_pair_self]
  exact TreeR.lt_of_lt_of_le hp hb

end LocalStar.Rootless

#check @LocalStar.Rootless.run3EnergyPositive_of_edgeApart
#print axioms LocalStar.Rootless.run3EnergyPositive_of_edgeApart
