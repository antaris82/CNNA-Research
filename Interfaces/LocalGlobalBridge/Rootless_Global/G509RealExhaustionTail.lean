import Rootless_Global.G508PrimitiveTraceFiniteSupport
import Rootless_Global.G337FiniteSupportExhaustionCoherence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealExhaustion_tail_iff (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealTailTight U ↔ ∀ k : TreeN, ∃ n : TreeN,
      OmegaRealPrimitiveExteriorBound U (omegaEdgeExhaustion n) (eps k) := by
  constructor
  · intro h k
    obtain ⟨A,_,hA⟩ := h k
    obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover A
    exact ⟨n,omegaRealExteriorBound_cover U A (omegaEdgeExhaustion n) hn (eps k) hA⟩
  · intro h k
    obtain ⟨n,hn⟩ := h k
    exact ⟨omegaEdgeExhaustion n,omegaEdgeExhaustion_nodup n,hn⟩

theorem omegaRealExhaustion_energy_mono (U : OmegaNode TreeN.zero → TreeR QStar)
    (n m : TreeN) (h : TreeN.PathLE n m) :
    omegaRealEnergyOn U (omegaEdgeExhaustion n) ≤ omegaRealEnergyOn U (omegaEdgeExhaustion m) :=
  omegaRealEnergyOn_cover_le U _ _ (omegaEdgeExhaustion_nodup n)
    (omegaEdgeExhaustion_nodup m) (omegaEdgeExhaustion_nested n m h)

theorem omegaRealExhaustion_isLUB_iff (U : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar) :
    TreeR.IsLUB (OmegaRealSampleEnergySet U) E ↔
      TreeR.IsLUB (fun x => ∃ n : TreeN, x = omegaRealEnergyOn U (omegaEdgeExhaustion n)) E := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨n,rfl⟩ := hx
      exact h.1 _ ⟨_,omegaEdgeExhaustion_nodup n,rfl⟩
    · intro y hy
      apply h.2
      intro x hx
      obtain ⟨F,hF,rfl⟩ := hx
      obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover F
      exact TreeR.le_trans (omegaRealEnergyOn_cover_le U F _ hF (omegaEdgeExhaustion_nodup n) hn)
        (hy _ ⟨n,rfl⟩)
  · intro h
    constructor
    · intro x hx
      obtain ⟨F,hF,rfl⟩ := hx
      obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover F
      exact TreeR.le_trans (omegaRealEnergyOn_cover_le U F _ hF (omegaEdgeExhaustion_nodup n) hn)
        (h.1 _ ⟨n,rfl⟩)
    · intro y hy
      apply h.2
      intro x hx
      obtain ⟨n,rfl⟩ := hx
      exact hy _ ⟨_,omegaEdgeExhaustion_nodup n,rfl⟩

theorem omegaRealExhaustion_tail_of_gap (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A) (E : TreeR QStar) (r : QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hnear : E ≤ omegaRealEnergyOn U A + TreeR.ofQ r) :
    OmegaRealPrimitiveExteriorBound U A r := by
  intro F hF
  let B := filterL (fun e => !memB e A) F
  have hB : NodupL B := nodup_filterL _ hF
  have hd : ∀ e, InL e A → InL e B → False := by
    intro e ha hb
    have hh := ((inL_filterL_iff (fun e => !memB e A) e F).mp hb).2
    rw [memB_true ha] at hh
    cases hh
  have hab := hE (appL A B) (nodup_appL_of_disj A B hA hB hd)
  have he : omegaRealEnergyOn U (appL A B) = omegaRealEnergyOn U A + omegaRealEnergyOn U B := by
    unfold omegaRealEnergyOn
    exact SComplex.sumRL_appL (omegaRealEdgeCost U) A B
  rw [he] at hab
  have hc := TreeR.add_le_add_left (-omegaRealEnergyOn U A) (TreeR.le_trans hab hnear)
  have hcanc (t : TreeR QStar) : -omegaRealEnergyOn U A + (omegaRealEnergyOn U A + t) = t := by
    rw [← add_assoc,neg_add_cancel,zero_add]
  rw [hcanc (omegaRealEnergyOn U B),hcanc (TreeR.ofQ r)] at hc
  rw [omegaRealExterior_sum_filter]
  exact hc

theorem omegaRealEnergyOn_le_probe_add_exterior (U : OmegaNode TreeN.zero → TreeR QStar)
    (A F : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A) (hF : NodupL F)
    (r : QStar) (hr : OmegaRealPrimitiveExteriorBound U A r) :
    omegaRealEnergyOn U F ≤ omegaRealEnergyOn U A + TreeR.ofQ r := by
  have hb := omegaRealEnergyOn_le_core_add_envelope U (omegaRealEdgeCost U) A F hA hF
    (fun e => TreeR.le_refl _)
  change omegaRealEnergyOn U F ≤ omegaRealEnergyOn U A + omegaRealEnergyOn U (filterL (fun e => !memB e A) F) at hb
  have hc := hr F hF
  rw [omegaRealExterior_sum_filter U A F] at hc
  exact TreeR.le_trans hb (TreeR.add_le_add_left (omegaRealEnergyOn U A) hc)

theorem omegaRealExhaustion_supData_sharp (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : TreeR.SupData (OmegaRealSampleEnergySet U)) (k : TreeN) :
    ∃ n : TreeN, TreeR.ofQ (D.u k) ≤ omegaRealEnergyOn U (omegaEdgeExhaustion n) + TreeR.ofQ (eps k) := by
  obtain ⟨F,hF,hEq⟩ := D.mem k
  obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover F
  have h := D.approx k
  rw [hEq] at h
  exact ⟨n,TreeR.le_trans h (TreeR.add_le_add_right (TreeR.ofQ (eps k))
    (omegaRealEnergyOn_cover_le U F _ hF (omegaEdgeExhaustion_nodup n) hn))⟩

end Rootless
end LocalStar
