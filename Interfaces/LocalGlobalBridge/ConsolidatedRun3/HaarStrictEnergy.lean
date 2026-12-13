import Rootless_Global.G592HaarEdgeCoordinatePair
import Rootless_Global.G675HaarMixtureDilationAndSymmetry
import Rootless_Global.G680HaarBinaryMixtureRadical
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.Run3

theorem edgeWitness_positive (p : OmegaNode TreeN.zero) (U : R174Vector p)
    (e : OmegaOrientedEdge TreeN.zero)
    (h : TreeR.RApart (omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential e) 𝟘) :
    𝟘 < omegaHaarCompletion_pair p U U := by
  let V := (omegaHaarNamedEnergyCompletion_pinned p U).potential
  let x := omegaRealEdgeDrop V e
  have hs : 𝟘 < x * x := by
    cases TreeR.apart_mul h h with
    | inl hn => exact False.elim (TreeR.not_lt_of_le (omegaReal_square_nonneg x) hn)
    | inr hp => exact hp
  have hb := (omegaHaarCompletion_energy_exact p U).1 (omegaRealEnergyOn V [e])
    ⟨[e], (show NodupL [e] from ⟨fun hmem => hmem.elim, trivial⟩), rfl⟩
  rw [omegaRealEnergyOn_singleton] at hb
  rw [omegaHaarCompletion_pair_self]
  exact TreeR.lt_of_lt_of_le hs hb

theorem doubleEdgeWitness_positive (p : OmegaNode TreeN.zero) (U : R174Vector p × R174Vector p)
    (e : OmegaOrientedEdge TreeN.zero)
    (h : TreeR.RApart (omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U.1).potential e) 𝟘 ∨
      TreeR.RApart (omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U.2).potential e) 𝟘) :
    𝟘 < r179DirectPair p U U := by
  unfold r179DirectPair
  cases h with
  | inl hx =>
    have hb := TreeR.add_le_add_left (omegaHaarCompletion_pair p U.1 U.1) (omegaHaarCompletion_pair_nonneg p U.2)
    rw [add_zero] at hb
    exact TreeR.lt_of_lt_of_le (edgeWitness_positive p U.1 e hx) hb
  | inr hy =>
    have hb := TreeR.add_le_add_right (omegaHaarCompletion_pair p U.2 U.2) (omegaHaarCompletion_pair_nonneg p U.1)
    rw [zero_add] at hb
    exact TreeR.lt_of_lt_of_le (edgeWitness_positive p U.2 e hy) hb

theorem strictEnergyNe_iff_markov (p : OmegaNode TreeN.zero) :
    (∀ U : R174Vector p, U ≠ omegaHaarCompletion_zero p → 𝟘 < omegaHaarCompletion_pair p U U) ↔
      TreeR.MarkovPrinciple := by
  constructor
  · intro hall
    apply (TreeR.neImpliesApart_iff_markov (K := QStar)).mp
    intro s hs
    let e : OmegaOrientedEdge TreeN.zero := (p, TreeN.zero)
    let A := r163EdgeUnit p e
    let U := omegaHaarCompletion_scale p s A
    have hA : omegaHaarCompletion_pair p A A = 𝟙 := r163EdgeUnit_pair_self p e
    have hcoord : omegaHaarCompletion_pair p A U = s := by
      change omegaHaarCompletion_pair p A (omegaHaarCompletion_scale p s A) = s
      rw [omegaHaarCompletion_pair_scale_right, hA, mul_one]
    have hU : U ≠ omegaHaarCompletion_zero p := by
      intro hz
      rw [hz, omegaHaarCompletion_pair_zero_right] at hcoord
      exact hs hcoord.symm
    have hnorm : omegaHaarCompletion_pair p U U = s * s := by
      change omegaHaarCompletion_pair p (omegaHaarCompletion_scale p s A) U = s * s
      rw [omegaHaarCompletion_pair_scale_left, hcoord]
    have hp := hall U hU
    rw [hnorm] at hp
    exact TreeR.apart_of_apart_mul_left (y := s) (Or.inr hp)
  · intro hm U hU
    have hn : omegaHaarCompletion_pair p U U ≠ 𝟘 := fun h => hU ((omegaHaarCompletion_pair_definite p U).mp h)
    cases (TreeR.neImpliesApart_iff_markov (K := QStar)).mpr hm _ hn with
    | inl h => exact False.elim (TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p U) h)
    | inr h => exact h

theorem doubleStrictEnergyNe_iff_markov (p : OmegaNode TreeN.zero) :
    (∀ U : R174Vector p × R174Vector p, U ≠ (omegaHaarCompletion_zero p, omegaHaarCompletion_zero p) →
      𝟘 < r179DirectPair p U U) ↔ TreeR.MarkovPrinciple := by
  constructor
  · intro h
    apply (strictEnergyNe_iff_markov p).mp
    intro X hX
    have hn : (X, omegaHaarCompletion_zero p) ≠ (omegaHaarCompletion_zero p, omegaHaarCompletion_zero p) :=
      fun he => hX (congrArg Prod.fst he)
    have hp := h (X, omegaHaarCompletion_zero p) hn
    change 𝟘 < omegaHaarCompletion_pair p X X + omegaHaarCompletion_pair p (omegaHaarCompletion_zero p) (omegaHaarCompletion_zero p) at hp
    rw [omegaHaarCompletion_pair_zero_left, add_zero] at hp
    exact hp
  · intro hm U hu
    let x := omegaHaarCompletion_pair p U.1 U.1
    let y := omegaHaarCompletion_pair p U.2 U.2
    have hx : 𝟘 ≤ x := omegaHaarCompletion_pair_nonneg p U.1
    have hy : 𝟘 ≤ y := omegaHaarCompletion_pair_nonneg p U.2
    have hn : x + y ≠ 𝟘 := by
      intro h
      obtain ⟨ha, hb⟩ := r180Nonneg_sum_zero x y ((TreeR.nonneg_iff _).1 hx) ((TreeR.nonneg_iff _).1 hy) h
      exact hu (Prod.ext ((omegaHaarCompletion_pair_definite p U.1).mp ha) ((omegaHaarCompletion_pair_definite p U.2).mp hb))
    have hxy := TreeR.add_le_add hx hy
    rw [zero_add] at hxy
    cases (TreeR.neImpliesApart_iff_markov (K := QStar)).mpr hm _ hn with
    | inl h => exact False.elim (TreeR.not_lt_of_le hxy h)
    | inr h => exact h

end LocalStar.Rootless.Run3

#check @LocalStar.Rootless.Run3.edgeWitness_positive
#check @LocalStar.Rootless.Run3.doubleEdgeWitness_positive
#check @LocalStar.Rootless.Run3.strictEnergyNe_iff_markov
#check @LocalStar.Rootless.Run3.doubleStrictEnergyNe_iff_markov
#print axioms LocalStar.Rootless.Run3.edgeWitness_positive
#print axioms LocalStar.Rootless.Run3.doubleEdgeWitness_positive
#print axioms LocalStar.Rootless.Run3.strictEnergyNe_iff_markov
#print axioms LocalStar.Rootless.Run3.doubleStrictEnergyNe_iff_markov
