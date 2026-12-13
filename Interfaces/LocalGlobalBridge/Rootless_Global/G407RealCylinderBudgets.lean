import Rootless_Global.G406RealFiniteNames

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealCylinderMean_square_le (q n : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (f : Word (Child q) → TreeR QStar) :
    omegaRealCylinderMean q n f * omegaRealCylinderMean q n f ≤ omegaRealCylinderPair q n f f := by
  obtain ⟨a,ha⟩ := omegaRealFiniteNames (omegaSectorWords q n) f
  let F : TreeN → Word (Child q) → TreeR QStar := fun i w => TreeR.ofQ ((a w).seq i)
  have hc : ∀ w, InL w (omegaSectorWords q n) → TreeR.ConvergesTo (fun i => F i w) (f w) := by
    intro w hw
    rw [← ha w hw]
    exact TreeR.ofQ_seq_converges (a w)
  have hm := omegaRealCylinderMean_converges q n F f hc
  have hs := omegaRealListSum_converges (omegaSectorWords q n)
    (fun i w => F i w * F i w) (fun w => f w * f w)
    (fun w hw => TreeR.converges_mul (hc w hw) (hc w hw))
  have hp := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ (omegaSectorCylinderWeight q n))) hs
  apply omegaConverges_le_of_pointwise _ _ _ _ (TreeR.converges_mul hm hm) hp
  intro i
  change omegaRealCylinderMean q n (F i) * omegaRealCylinderMean q n (F i) ≤ omegaRealCylinderPair q n (F i) (F i)
  dsimp only [F]
  rw [omegaRealCylinderMean_ofQ,omegaRealCylinderPair_ofQ,← TreeR.ofQ_mul]
  exact TreeR.ofQ_le_ofQ (omegaSectorCylinderMean_square_le q n hq _)

theorem omegaRealCylinder_rootMean_local_bound (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (k : TreeN) :
    (U root + -omegaRealCylinderMean q k (fun w => U (omegaSelectedWordNode TreeN.zero root w))) *
      (U root + -omegaRealCylinderMean q k (fun w => U (omegaSelectedWordNode TreeN.zero root w))) ≤
      TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero k) *
        omegaRealEnergyOn U (omegaSectorWindowEdges q TreeN.zero root TreeN.zero k) := by
  let F := omegaSectorWindowEdges q TreeN.zero root TreeN.zero k
  let L := mapL (omegaSelectedWordNode TreeN.zero root) (omegaSectorWords q k)
  let P := mapL Prod.fst F
  let T := mapL (fun e : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero e.1 e.2) F
  let S := root :: appL L (appL P T)
  obtain ⟨a,ha⟩ := omegaRealFiniteNames S U
  let V : TreeN → OmegaNode TreeN.zero → QStar := fun i x => (a x).seq i
  have hc : ∀ x, InL x S → TreeR.ConvergesTo (fun i => TreeR.ofQ (V i x)) (U x) := by
    intro x hx
    rw [← ha x hx]
    exact TreeR.ofQ_seq_converges (a x)
  have hr := hc root (Or.inl rfl)
  have hm := omegaRealCylinderMean_converges q k
    (fun i w => TreeR.ofQ (V i (omegaSelectedWordNode TreeN.zero root w)))
    (fun w => U (omegaSelectedWordNode TreeN.zero root w)) (by
      intro w hw
      exact hc _ (Or.inr (inL_appL_left _ (inL_mapL _ hw))))
  have hd := TreeR.converges_add hr (TreeR.converges_neg hm)
  have he := omegaRealEnergyOn_pointwise_converges F (fun i x => TreeR.ofQ (V i x)) U (by
    intro e he
    constructor
    · exact hc _ (Or.inr (inL_appL_right _ (inL_appL_left _ (inL_mapL Prod.fst he))))
    · exact hc _ (Or.inr (inL_appL_right _ (inL_appL_right _
        (inL_mapL (fun e : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero e.1 e.2) he)))))
  have hb := TreeR.converges_mul
    (omegaRealConverges_constant (TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero k))) he
  apply omegaConverges_le_of_pointwise _ _ _ _ (TreeR.converges_mul hd hd) hb
  intro i
  have h := TreeR.ofQ_le_ofQ (omegaSectorCylinder_rootMean_local_bound q hq TreeN.zero root (V i) k)
  rw [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,
    ← omegaRealCylinderMean_ofQ,← omegaRealEnergyOn_ofQ] at h
  exact h

end Rootless
end LocalStar
