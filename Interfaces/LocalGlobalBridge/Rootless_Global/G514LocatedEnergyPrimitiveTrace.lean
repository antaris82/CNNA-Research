import Rootless_Global.G513PrimitiveEnergyCertificateEquivalence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaRealEnergyLocatedUpper (c : CSeq QStar) (k : TreeN) : QStar :=
  TreeR.approxAt c (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))) +
    eps (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k))))

theorem omegaRealEnergyLocatedUpper_bounds (c : CSeq QStar) (k : TreeN) :
    TreeR.mkR c ≤ TreeR.ofQ (omegaRealEnergyLocatedUpper c k) ∧
      TreeR.ofQ (omegaRealEnergyLocatedUpper c k) ≤ TreeR.mkR c + TreeR.ofQ (eps (TreeN.succ (TreeN.succ (TreeN.succ k)))) := by
  have hc := TreeR.approxAt_close c (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k))))
  unfold omegaRealEnergyLocatedUpper
  rw [TreeR.ofQ_add]
  refine ⟨hc.1,?_⟩
  have hh := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))))) hc.2
  rw [add_assoc,omegaRealDoubleEps_succ (TreeN.succ (TreeN.succ (TreeN.succ k)))] at hh
  exact hh

theorem omegaRealEnergyLocatedUpper_sharp (U : OmegaNode TreeN.zero → TreeR QStar)
    (c : CSeq QStar) (hn : OmegaRealEnergyNearProbes U (TreeR.mkR c)) :
    ∀ k, ∃ n, TreeR.ofQ (omegaRealEnergyLocatedUpper c k) ≤
      omegaRealEnergyOn U (omegaEdgeExhaustion n) + TreeR.ofQ (eps (TreeN.succ (TreeN.succ k))) := by
  intro k
  let j := TreeN.succ (TreeN.succ (TreeN.succ k))
  obtain ⟨F,hF,hnear⟩ := hn j
  obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover F
  have hmono := omegaRealEnergyOn_cover_le U F (omegaEdgeExhaustion n) hF (omegaEdgeExhaustion_nodup n) hn
  have h1 := TreeR.le_trans hnear (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) j)) hmono)
  have h2 := TreeR.le_add_add (omegaRealEnergyLocatedUpper_bounds c k).2 h1
  change TreeR.ofQ (omegaRealEnergyLocatedUpper c k) ≤
    omegaRealEnergyOn U (omegaEdgeExhaustion n) + TreeR.ofQ (eps j + eps j) at h2
  rw [eps_succ_add (TreeN.succ (TreeN.succ k))] at h2
  exact ⟨n,h2⟩

def omegaPrimitiveTruncation_of_locatedEnergy (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (a : CSeq QStar) (ha : TreeR.mkR a = U root)
    (c : CSeq QStar) (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ TreeR.mkR c)
    (hn : OmegaRealEnergyNearProbes U (TreeR.mkR c)) : OmegaPrimitiveTruncationData root U :=
  let u := omegaRealEnergyLocatedUpper c
  let hs := omegaRealExhaustionSearch_exists U names hnames u (omegaRealEnergyLocatedUpper_sharp U c hn)
  { cuts := fun n => omegaEdgeExhaustion (omegaRealExhaustionSearchIndex names u hs (TreeN.succ (n+n)))
    nodup := fun _ => omegaEdgeExhaustion_nodup _
    tail := fun n => omegaRealExhaustionSearchIndex_tail U names hnames u hs
      (fun k F hF => TreeR.le_trans (hE F hF) (omegaRealEnergyLocatedUpper_bounds c k).1) (TreeN.succ (n+n))
    anchorName := a
    anchorValue := ha
    edgeNames := fun _ => names
    edgeValues := fun _ e _ => hnames e }

theorem omegaPrimitiveLocatedEnergy_truncationData (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (E : TreeR QStar) (hE : TreeR.IsLUB (OmegaRealSampleEnergySet U) E)
    (ht : OmegaRealTailTight U) : Nonempty (OmegaPrimitiveTruncationData root U) := by
  obtain ⟨a,ha⟩ := TreeR.exists_rep (U root)
  obtain ⟨c,hc⟩ := TreeR.exists_rep E
  have hn := (omegaRealEnergyNearProbes_iff_tailTight U E hE).mpr ht
  rw [← hc] at hn
  have hu : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ TreeR.mkR c := by
    intro F hF
    rw [hc]
    exact hE.1 _ ⟨F,hF,rfl⟩
  exact ⟨omegaPrimitiveTruncation_of_locatedEnergy root U names hnames a ha c hu hn⟩

theorem omegaPrimitiveLocatedEnergy_formDomain (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (E : TreeR QStar) (hE : TreeR.IsLUB (OmegaRealSampleEnergySet U) E)
    (ht : OmegaRealTailTight U) :
    ∃ f : OmegaHaarCompletion _ hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f := by
  obtain ⟨D⟩ := omegaPrimitiveLocatedEnergy_truncationData root U names hnames E hE ht
  exact omegaPrimitiveTruncation_formDomain b root hq hp hpos U D

end Rootless
end LocalStar
