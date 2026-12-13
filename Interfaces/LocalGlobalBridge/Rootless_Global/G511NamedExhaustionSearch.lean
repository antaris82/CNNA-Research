import Rootless_Global.G509RealExhaustionTail
import Rootless_Global.G510CertifiedBooleanSearch

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaRealNamedEnergySeq (names : OmegaOrientedEdge TreeN.zero → CSeq QStar) :
    List (OmegaOrientedEdge TreeN.zero) → CSeq QStar
  | [] => constSeq 𝟘
  | e :: F => addSeq (mulSeq (names e) (names e)) (omegaRealNamedEnergySeq names F)

theorem omegaRealNamedEnergySeq_rep (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar) (F : List (OmegaOrientedEdge TreeN.zero))
    (h : ∀ e, InL e F → TreeR.mkR (names e) = omegaRealEdgeDrop U e) :
    TreeR.mkR (omegaRealNamedEnergySeq names F) = omegaRealEnergyOn U F := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    change TreeR.mkR (addSeq (mulSeq (names e) (names e)) (omegaRealNamedEnergySeq names F)) =
      omegaRealEdgeCost U e + omegaRealEnergyOn U F
    rw [← TreeR.add_mk,← TreeR.mul_mk,h e (Or.inl rfl),ih (fun d hd => h d (Or.inr hd))] <;> rfl

def omegaRealExhaustionSearchApprox (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (k n : TreeN) : QStar :=
  TreeR.approxAt (omegaRealNamedEnergySeq names (omegaEdgeExhaustion n)) (TreeN.succ (TreeN.succ k))

theorem omegaRealExhaustionSearchApprox_close (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e) (k n : TreeN) :
    TreeR.RClose (omegaRealEnergyOn U (omegaEdgeExhaustion n))
      (TreeR.ofQ (omegaRealExhaustionSearchApprox names k n)) (eps (TreeN.succ (TreeN.succ k))) := by
  have h := TreeR.approxAt_close (omegaRealNamedEnergySeq names (omegaEdgeExhaustion n)) (TreeN.succ (TreeN.succ k))
  rw [omegaRealNamedEnergySeq_rep U names (omegaEdgeExhaustion n) (fun e _ => hnames e)] at h
  exact h

def omegaRealExhaustionSearchTest (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (upper : TreeN → QStar) (k n : TreeN) : Bool :=
  decide (upper k ≤ omegaRealExhaustionSearchApprox names k n + eps (TreeN.succ k))

theorem omegaRealExhaustionSearchTest_complete (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (upper : TreeN → QStar) (k n : TreeN)
    (h : TreeR.ofQ (upper k) ≤ omegaRealEnergyOn U (omegaEdgeExhaustion n) + TreeR.ofQ (eps (TreeN.succ (TreeN.succ k)))) :
    omegaRealExhaustionSearchTest names upper k n = true := by
  apply decide_eq_true
  apply TreeR.le_of_ofQ_le
  rw [TreeR.ofQ_add]
  have hc := omegaRealExhaustionSearchApprox_close U names hnames k n
  have hh := TreeR.le_add_add h hc.1
  rw [eps_succ_add] at hh
  exact hh

theorem omegaRealExhaustionSearchTest_sound (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (upper : TreeN → QStar) (k n : TreeN)
    (h : omegaRealExhaustionSearchTest names upper k n = true) :
    TreeR.ofQ (upper k) ≤ omegaRealEnergyOn U (omegaEdgeExhaustion n) + TreeR.ofQ (eps k) := by
  have ht : upper k ≤ omegaRealExhaustionSearchApprox names k n + eps (TreeN.succ k) := of_decide_eq_true h
  have h1 := TreeR.ofQ_le_ofQ ht
  rw [TreeR.ofQ_add] at h1
  have hc := omegaRealExhaustionSearchApprox_close U names hnames k n
  have h2 := TreeR.le_add_add h1 hc.2
  have he : eps (K := QStar) (TreeN.succ k) + eps (TreeN.succ (TreeN.succ k)) ≤ eps k := by
    have hh := TOField.add_le_add_left (eps (K := QStar) (TreeN.succ k)) (eps_succ_le (K := QStar) (TreeN.succ k))
    rw [eps_succ_add] at hh
    exact hh
  exact TreeR.le_trans h2 (TreeR.add_le_add_left (omegaRealEnergyOn U (omegaEdgeExhaustion n)) (TreeR.ofQ_le_ofQ he))

theorem omegaRealExhaustionSearch_exists (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (upper : TreeN → QStar)
    (hsharp : ∀ k, ∃ n, TreeR.ofQ (upper k) ≤ omegaRealEnergyOn U (omegaEdgeExhaustion n) + TreeR.ofQ (eps (TreeN.succ (TreeN.succ k)))) :
    ∀ k, ∃ n, omegaRealExhaustionSearchTest names upper k n = true := by
  intro k
  obtain ⟨n,hn⟩ := hsharp k
  exact ⟨n,omegaRealExhaustionSearchTest_complete U names hnames upper k n hn⟩

def omegaRealExhaustionSearchIndex (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (upper : TreeN → QStar) (h : ∀ k, ∃ n, omegaRealExhaustionSearchTest names upper k n = true)
    (k : TreeN) : TreeN :=
  omegaBooleanSearch_first (omegaRealExhaustionSearchTest names upper k) (h k)

theorem omegaRealExhaustionSearchIndex_tail (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e)
    (upper : TreeN → QStar) (h : ∀ k, ∃ n, omegaRealExhaustionSearchTest names upper k n = true)
    (hupper : ∀ k F, NodupL F → omegaRealEnergyOn U F ≤ TreeR.ofQ (upper k)) (k : TreeN) :
    OmegaRealPrimitiveExteriorBound U (omegaEdgeExhaustion (omegaRealExhaustionSearchIndex names upper h k)) (eps k) := by
  let n := omegaRealExhaustionSearchIndex names upper h k
  have ht : omegaRealExhaustionSearchTest names upper k n = true := omegaBooleanSearch_first_true _ (h k)
  exact omegaRealExhaustion_tail_of_gap U (omegaEdgeExhaustion n) (omegaEdgeExhaustion_nodup n)
    (TreeR.ofQ (upper k)) (eps k) (hupper k)
    (omegaRealExhaustionSearchTest_sound U names hnames upper k n ht)

end Rootless
end LocalStar
