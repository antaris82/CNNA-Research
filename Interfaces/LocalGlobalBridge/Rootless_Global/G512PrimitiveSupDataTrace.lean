import Rootless_Global.G511NamedExhaustionSearch

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaRealSupDataSearchIndex (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (D : TreeR.SupData (OmegaRealSampleEnergySet U)) : TreeN → TreeN :=
  omegaRealExhaustionSearchIndex names (fun k => D.u (TreeN.succ (TreeN.succ k)))
    (omegaRealExhaustionSearch_exists U names hnames _
      (fun k => omegaRealExhaustion_supData_sharp U D (TreeN.succ (TreeN.succ k))))

theorem omegaRealSupDataSearchIndex_tail (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (D : TreeR.SupData (OmegaRealSampleEnergySet U)) (k : TreeN) :
    OmegaRealPrimitiveExteriorBound U (omegaEdgeExhaustion (omegaRealSupDataSearchIndex U names hnames D k)) (eps k) := by
  unfold omegaRealSupDataSearchIndex
  apply omegaRealExhaustionSearchIndex_tail U names hnames
  intro j F hF
  exact D.upper (TreeN.succ (TreeN.succ j)) _ ⟨F,hF,rfl⟩

def omegaPrimitiveTruncationData_of_supData (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (a : CSeq QStar) (ha : TreeR.mkR a = U root)
    (D : TreeR.SupData (OmegaRealSampleEnergySet U)) : OmegaPrimitiveTruncationData root U where
  cuts := fun n => omegaEdgeExhaustion (omegaRealSupDataSearchIndex U names hnames D (TreeN.succ (n+n)))
  nodup := fun _ => omegaEdgeExhaustion_nodup _
  tail := fun n => omegaRealSupDataSearchIndex_tail U names hnames D (TreeN.succ (n+n))
  anchorName := a
  anchorValue := ha
  edgeNames := fun _ => names
  edgeValues := fun _ e _ => hnames e

theorem omegaPrimitiveSupData_formDomain (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (D : TreeR.SupData (OmegaRealSampleEnergySet U)) :
    ∃ f : OmegaHaarCompletion _ hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f := by
  obtain ⟨a,ha⟩ := TreeR.exists_rep (U root)
  exact omegaPrimitiveTruncation_formDomain b root hq hp hpos U
    (omegaPrimitiveTruncationData_of_supData root U names hnames a ha D)

theorem omegaRationalPrimitiveSupData_formDomain (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (U : OmegaNode TreeN.zero → QStar)
    (D : TreeR.SupData (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (U v)))) :
    ∃ f : OmegaHaarCompletion _ hq, OmegaHaarTrackedFormDomain hq hp f ∧
      OmegaRealCylinderTraceOf hq root (fun v => TreeR.ofQ (U v)) f := by
  exact omegaPrimitiveSupData_formDomain b root hq hp hpos (fun v => TreeR.ofQ (U v))
    (fun e => constSeq (omegaEdgeDrop TreeN.zero U e))
    (fun e => (omegaRealEdgeDrop_ofQ U e).symm) D

end Rootless
end LocalStar
