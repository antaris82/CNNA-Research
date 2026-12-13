import Rootless_Global.G0j52UniformEnergyEnvelope
import Rootless_Global.G304FiniteSupportEnergyLimit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaEnergyLUB_le_core_add_tail
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (E : TreeR QStar) (hE : TreeR.IsLUB (OmegaRealSampleEnergySet W) E)
    (M : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hdom : ∀ e, omegaRealEdgeCost W e ≤ M e)
    (H : List (OmegaOrientedEdge TreeN.zero)) (hH : NodupL H)
    (k : TreeN)
    (htail : ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      SComplex.sumRL (filterL (fun e => !memB e H) F) M ≤
        TreeR.ofQ (eps (K := QStar) k)) :
    E ≤ omegaRealEnergyOn W H + TreeR.ofQ (eps (K := QStar) k) := by
  apply hE.2
  intro x hx
  obtain ⟨F, hF, rfl⟩ := hx
  exact TreeR.le_trans (omegaRealEnergyOn_le_core_add_envelope W M H F hH hF hdom)
    (TreeR.add_le_add_left (omegaRealEnergyOn W H) (htail F hF))

theorem omegaPinnedRealEdgewise_tightSuprema_converge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hEdge : OmegaPinnedRealEdgewiseConverges V L)
    (E : TreeN → TreeR QStar) (EL : TreeR QStar)
    (hE : ∀ n, TreeR.IsLUB (OmegaRealSampleEnergySet (V n).potential) (E n))
    (hEL : TreeR.IsLUB (OmegaRealSampleEnergySet L.potential) EL)
    (M : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hdom : ∀ n e, omegaRealEdgeCost (V n).potential e ≤ M e)
    (htight : OmegaRealEdgeEnvelopeTight M) :
    TreeR.ConvergesTo E EL := by
  have hLdom : ∀ e, omegaRealEdgeCost L.potential e ≤ M e := by
    intro e
    have he := hEdge e
    have hc := TreeR.converges_mul he he
    apply omegaConverges_le_of_eventual_bound
      (fun n => omegaRealEdgeCost (V n).potential e)
      (omegaRealEdgeCost L.potential e) (M e) hc TreeN.zero
    intro n _
    exact hdom n e
  intro k
  obtain ⟨H, hH, htail⟩ := htight (TreeN.succ k)
  have hc := omegaPinnedRealEdgewiseConverges_energyOn V L hEdge H
  obtain ⟨N, hN⟩ := hc (TreeN.succ k)
  refine ⟨N, ?_⟩
  intro n hn
  have hlim := hN n hn
  have hVlower : omegaRealEnergyOn (V n).potential H ≤ E n :=
    (hE n).1 _ ⟨H, hH, rfl⟩
  have hLlower : omegaRealEnergyOn L.potential H ≤ EL :=
    hEL.1 _ ⟨H, hH, rfl⟩
  have hVupper := omegaEnergyLUB_le_core_add_tail (V n).potential (E n) (hE n)
    M (hdom n) H hH (TreeN.succ k) htail
  have hLupper := omegaEnergyLUB_le_core_add_tail L.potential EL hEL
    M hLdom H hH (TreeN.succ k) htail
  constructor
  · have h1 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hlim.1
    have h2 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hLlower
    have ht := TreeR.le_trans hVupper (TreeR.le_trans h1 (by
      rw [add_assoc, omegaRealDoubleEps_succ]
      exact h2))
    exact ht
  · have h1 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hlim.2
    have h2 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hVlower
    have ht := TreeR.le_trans hLupper (TreeR.le_trans h1 (by
      rw [add_assoc, omegaRealDoubleEps_succ]
      exact h2))
    exact ht

theorem omegaPinnedRealStrong_tightSuprema_converge
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hStrong : OmegaPinnedRealStrongConverges V L)
    (E : TreeN → TreeR QStar) (EL : TreeR QStar)
    (hE : ∀ n, TreeR.IsLUB (OmegaRealSampleEnergySet (V n).potential) (E n))
    (hEL : TreeR.IsLUB (OmegaRealSampleEnergySet L.potential) EL)
    (M : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (hdom : ∀ n e, omegaRealEdgeCost (V n).potential e ≤ M e)
    (htight : OmegaRealEdgeEnvelopeTight M) :
    TreeR.ConvergesTo E EL :=
  omegaPinnedRealEdgewise_tightSuprema_converge V L
    (omegaPinnedRealStrongConverges_edgewise V L hStrong)
    E EL hE hEL M hdom htight

theorem omegaRealEnergySupData_edgeTight
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (D : TreeR.SupData (OmegaRealSampleEnergySet W)) :
    OmegaRealEdgeEnvelopeTight (omegaRealEdgeCost W) := by
  intro k
  obtain ⟨H, hH, hmem⟩ := D.mem (TreeN.succ (TreeN.succ k))
  refine ⟨H, hH, ?_⟩
  intro F hF
  let O := filterL (fun e => !memB e H) F
  have hO : NodupL O := nodup_filterL _ hF
  have hd : ∀ e, InL e H → InL e O → False := by
    intro e heH heO
    have h1 : memB e H = true := memB_true heH
    have h2 : (!memB e H) = true := ((inL_filterL_iff _ e F).mp heO).2
    rw [h1] at h2
    cases h2
  have hHO : NodupL (appL H O) := nodup_appL_of_disj H O hH hO hd
  have hle : omegaRealEnergyOn W H + SComplex.sumRL O (omegaRealEdgeCost W) ≤ D.sup := by
    have h := D.le_sup ⟨appL H O, hHO, rfl⟩
    change SComplex.sumRL (appL H O) (omegaRealEdgeCost W) ≤ D.sup at h
    rw [SComplex.sumRL_appL] at h
    exact h
  have happrox := D.sup_approx k
  rw [hmem] at happrox
  have hsum := TreeR.le_trans hle happrox
  have hcancel := TreeR.add_le_add_left (-omegaRealEnergyOn W H) hsum
  rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at hcancel
  exact hcancel

theorem omegaPinnedRealStrong_eventualCore
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hStrong : OmegaPinnedRealStrongConverges V L)
    (D : TreeR.SupData (OmegaRealSampleEnergySet L.potential)) :
    ∀ k, ∃ H : List (OmegaOrientedEdge TreeN.zero), NodupL H ∧
      (D.sup ≤ omegaRealEnergyOn L.potential H + TreeR.ofQ (eps (K := QStar) k)) ∧
      ∃ N, ∀ n, TreeN.PathLE N n →
        ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
          omegaRealEnergyOn (V n).potential F ≤
            omegaRealEnergyOn (V n).potential H + TreeR.ofQ (eps (K := QStar) k) := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨H, hH, htail⟩ := omegaRealEnergySupData_edgeTight L.potential D j
  obtain ⟨N, hN⟩ := hStrong j
  have hjk : TreeN.PathLE k j := TreeN.le_trans (TreeN.le_succ k) (TreeN.le_succ (TreeN.succ k))
  have hLcore := omegaEnergyLUB_le_core_add_tail L.potential D.sup D.isLUB
    (omegaRealEdgeCost L.potential) (fun e => TreeR.le_refl _) H hH j htail
  have hLcoreK := TreeR.le_trans hLcore (TreeR.add_le_add_left
    (omegaRealEnergyOn L.potential H) (TreeR.ofQ_le_ofQ (eps_le_eps hjk)))
  refine ⟨H, hH, hLcoreK, N, ?_⟩
  intro n hn F hF
  let O := filterL (fun e => !memB e H) F
  have hO : NodupL O := nodup_filterL _ hF
  have hL : omegaRealEnergyOn L.potential O ≤ TreeR.ofQ (eps (K := QStar) j) :=
    htail F hF
  have hD : omegaRealEnergyOn (fun v => L.potential v + -(V n).potential v) O ≤
      TreeR.ofQ (eps (K := QStar) j) := hN n hn O hO
  have hf : (V n).potential = fun v => L.potential v + -(L.potential v + -(V n).potential v) := by
    funext v
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  have htri := omegaRealEnergyOn_triangle L.potential
    (fun v => -(L.potential v + -(V n).potential v)) O
  rw [omegaRealEnergyOn_neg, ← hf] at htri
  have hbound := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hL)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hD)
  have hsmall := TreeR.le_trans htri hbound
  have heps : omegaRealTwo * TreeR.ofQ (eps (K := QStar) j) +
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) j) =
      TreeR.ofQ (eps (K := QStar) k) := omegaRealFourEps_shift k
  rw [heps] at hsmall
  have hcore := omegaRealEnergyOn_le_core_add_envelope (V n).potential
    (omegaRealEdgeCost (V n).potential) H F hH hF (fun e => TreeR.le_refl _)
  exact TreeR.le_trans hcore (TreeR.add_le_add_left (omegaRealEnergyOn (V n).potential H) hsmall)

theorem omegaPinnedRealStrong_supData_energy_converges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (hStrong : OmegaPinnedRealStrongConverges V L)
    (E : TreeN → TreeR QStar)
    (hE : ∀ n, TreeR.IsLUB (OmegaRealSampleEnergySet (V n).potential) (E n))
    (D : TreeR.SupData (OmegaRealSampleEnergySet L.potential)) :
    TreeR.ConvergesTo E D.sup := by
  intro k
  obtain ⟨H, hH, hLcore, N, hN⟩ :=
    omegaPinnedRealStrong_eventualCore V L hStrong D (TreeN.succ k)
  have he := omegaPinnedRealStrongConverges_edgewise V L hStrong
  have hc := omegaPinnedRealEdgewiseConverges_energyOn V L he H
  obtain ⟨Nf, hNf⟩ := hc (TreeN.succ k)
  refine ⟨TreeN.maxN N Nf, ?_⟩
  intro n hn
  have hnN : TreeN.PathLE N n := TreeN.le_trans (TreeN.le_maxN_left _ _) hn
  have hnNf : TreeN.PathLE Nf n := TreeN.le_trans (TreeN.le_maxN_right _ _) hn
  have hfin := hNf n hnNf
  have hVcore : E n ≤ omegaRealEnergyOn (V n).potential H +
      TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) := by
    apply (hE n).2
    intro x hx
    obtain ⟨F, hF, rfl⟩ := hx
    exact hN n hnN F hF
  have hVlower : omegaRealEnergyOn (V n).potential H ≤ E n :=
    (hE n).1 _ ⟨H, hH, rfl⟩
  have hLlower : omegaRealEnergyOn L.potential H ≤ D.sup :=
    D.le_sup ⟨H, hH, rfl⟩
  constructor
  · have h1 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hfin.1
    have h2 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hLlower
    exact TreeR.le_trans hVcore (TreeR.le_trans h1 (by
      rw [add_assoc, omegaRealDoubleEps_succ]
      exact h2))
  · have h1 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hfin.2
    have h2 := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) k)) hVlower
    exact TreeR.le_trans hLcore (TreeR.le_trans h1 (by
      rw [add_assoc, omegaRealDoubleEps_succ]
      exact h2))

end Rootless
end LocalStar
