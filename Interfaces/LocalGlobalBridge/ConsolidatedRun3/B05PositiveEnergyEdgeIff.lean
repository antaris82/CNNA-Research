import Rootless_Global.G593HaarFiniteEdgeProjection
import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.Run3

theorem positiveEnergy_iff_edgeApartZero (p : OmegaNode TreeN.zero)
    (U : OmegaHaarNamedEnergyCompletion p) :
    𝟘 < omegaHaarCompletion_pair p U U ↔
      ∃ e, TreeR.RApart (r164EdgeCoord p U e) (r164EdgeCoord p (omegaHaarCompletion_zero p) e) := by
  let V := (omegaHaarNamedEnergyCompletion_pinned p U).potential
  have hz (e : OmegaOrientedEdge TreeN.zero) :
      r164EdgeCoord p (omegaHaarCompletion_zero p) e = 𝟘 :=
    omegaHaarCompletion_pair_zero_left p (r163EdgeUnit p e)
  constructor
  · intro hp
    rw [omegaHaarCompletion_pair_self] at hp
    obtain ⟨q, hq, hqE⟩ := TreeR.exists_rat_between hp
    have hq0 : (𝟘 : QStar) < q :=
      TreeR.lt_of_ofQ_lt (by rw [TreeR.ofQ_zero]; exact hq)
    obtain ⟨k, hk⟩ := TOField.exists_eps_lt hq0
    let t : TreeR QStar := TreeR.ofQ (eps (K := QStar) k)
    have ht : t < omegaHaarCompletion_energy p U :=
      TreeR.lt_trans (TreeR.ofQ_lt_ofQ hk) hqE
    obtain ⟨n, hn⟩ := omegaHaarCompletion_exhaustion_converges p U k
    let F := omegaEdgeExhaustion n
    have hbound : omegaHaarCompletion_energy p U ≤ omegaRealEnergyOn V F + t :=
      (hn n (TreeN.le_refl n)).2
    have hF := TreeR.add_lt_add_right (-t) (TreeR.lt_of_lt_of_le ht hbound)
    rw [add_neg_cancel, CRing.add_sub_cancel_right] at hF
    have pick (L : List (OmegaOrientedEdge TreeN.zero)) :
        𝟘 < omegaRealEnergyOn V L → ∃ e, InL e L ∧ 𝟘 < omegaRealEdgeCost V e := by
      induction L with
      | nil =>
        intro h
        exact False.elim (TreeR.lt_irrefl (𝟘 : TreeR QStar) h)
      | cons e L ih =>
        intro h
        change 𝟘 < omegaRealEdgeCost V e + omegaRealEnergyOn V L at h
        rcases TreeR.lt_cotrans (omegaRealEnergyOn V L) h with hL | he
        · obtain ⟨d, hd, hdpos⟩ := ih hL
          exact ⟨d, Or.inr hd, hdpos⟩
        · have hw := TreeR.add_lt_add_right (-(omegaRealEnergyOn V L)) he
          rw [add_neg_cancel, CRing.add_sub_cancel_right] at hw
          exact ⟨e, Or.inl rfl, hw⟩
    obtain ⟨e, _, he⟩ := pick F hF
    refine ⟨e, ?_⟩
    rw [hz, r164EdgeCoord_drop]
    exact TreeR.apart_of_apart_mul_left
      (Or.inr he : TreeR.RApart (omegaRealEdgeDrop V e * omegaRealEdgeDrop V e) 𝟘)
  · rintro ⟨e, he⟩
    rw [hz, r164EdgeCoord_drop] at he
    have hs : TreeR.RApart (omegaRealEdgeCost V e) 𝟘 := TreeR.apart_mul he he
    have hp : 𝟘 < omegaRealEdgeCost V e := by
      rcases hs with hn | hp
      · exact False.elim (TreeR.not_lt_of_le (omegaRealEdgeCost_nonneg V e) hn)
      · exact hp
    have hnd : NodupL [e] := ⟨fun hmem => hmem.elim, trivial⟩
    have hb := (omegaHaarCompletion_energy_exact p U).1 (omegaRealEnergyOn V [e]) ⟨[e], hnd, rfl⟩
    rw [omegaRealEnergyOn_singleton] at hb
    rw [omegaHaarCompletion_pair_self]
    exact TreeR.lt_of_lt_of_le hp hb

end LocalStar.Rootless.Run3

#check @LocalStar.Rootless.Run3.positiveEnergy_iff_edgeApartZero
#print axioms LocalStar.Rootless.Run3.positiveEnergy_iff_edgeApartZero
