import Rootless_Global.G374SelectedIntrinsicClosure

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSelectedSoftStage (U : OmegaNode TreeN.zero → QStar) (n : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  fun v => omegaSoftThreshold (eps n) (U v)

theorem omegaSelectedSoftStage_selected (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (hI : OmegaSelectedRationalIntrinsic root cs U) (n : TreeN) :
    OmegaFiniteSelectedVariation root cs (omegaSelectedSoftStage U n) := by
  obtain ⟨S,hS,hsmall⟩ := hI.2.2.1 n
  exact omegaSoftThreshold_selected root cs hcs U (eps n) (eps_nonneg n) hI.1 hI.2.1 S hS hsmall

def omegaSelectedSoftPrecisionIndex (A : List (OmegaOrientedEdge TreeN.zero)) (k : TreeN) : TreeN :=
  TreeN.succ (epsIndex (eps (K := QStar) (TreeN.succ k) * inv (natCast (countL A) + 𝟙)))

theorem omegaSelectedSoftPrecisionIndex_bound (A : List (OmegaOrientedEdge TreeN.zero)) (k : TreeN) :
    natCast (countL A) * ((eps (K := QStar) (omegaSelectedSoftPrecisionIndex A k) + eps (omegaSelectedSoftPrecisionIndex A k)) *
      (eps (omegaSelectedSoftPrecisionIndex A k) + eps (omegaSelectedSoftPrecisionIndex A k))) ≤ eps (TreeN.succ k) := by
  let N : QStar := natCast (countL A)
  let d := eps (K := QStar) (TreeN.succ k)
  have hN : 𝟘 ≤ N := natCast_nonneg _
  have hNp : 𝟘 < N + 𝟙 := TOField.lt_of_lt_of_le zero_lt_one (by
    have hh := add_le_add_right (𝟙 : QStar) hN
    rw [zero_add] at hh
    exact hh)
  have hd : 𝟘 < d := eps_pos _
  let i := epsIndex (d * inv (N + 𝟙))
  have hi : eps (K := QStar) i < d * inv (N + 𝟙) := eps_epsIndex_lt (mul_pos hd (inv_pos hNp))
  change N * ((eps (K := QStar) (TreeN.succ i) + eps (TreeN.succ i)) *
    (eps (TreeN.succ i) + eps (TreeN.succ i))) ≤ d
  rw [eps_succ_add]
  have hs : eps (K := QStar) i * eps i ≤ eps i := by
    have hh := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) i) (eps_le_one (K := QStar) i)
    rw [mul_one] at hh
    exact hh
  have hx := mul_le_mul_of_nonneg_left (le_of_lt hNp) (le_of_lt hi)
  rw [mul_left_comm, mul_inv_self (ne_zero_of_pos hNp), mul_one] at hx
  exact le_trans (mul_le_mul_of_nonneg_left hN hs)
    (le_trans (mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) i) (le_add_of_nonneg_right zero_le_one)) hx)

theorem omegaSelectedSoftPrecisionIndex_later (A : List (OmegaOrientedEdge TreeN.zero)) (k n : TreeN)
    (h : TreeN.PathLE (omegaSelectedSoftPrecisionIndex A k) n) :
    natCast (countL A) * ((eps (K := QStar) n + eps n) * (eps n + eps n)) ≤ eps (TreeN.succ k) := by
  have he : eps (K := QStar) n ≤ eps (omegaSelectedSoftPrecisionIndex A k) := eps_le_eps h
  have hp := add_le_add he he
  have hz : (𝟘 : QStar) ≤ eps n + eps n := by
    have hh := add_le_add (eps_nonneg (K := QStar) n) (eps_nonneg (K := QStar) n)
    rw [add_zero] at hh
    exact hh
  exact le_trans (mul_le_mul_of_nonneg_left (natCast_nonneg _) (mul_le_mul hz hp hz hp))
    (omegaSelectedSoftPrecisionIndex_bound A k)

theorem omegaSelectedSoftStage_error (U : OmegaNode TreeN.zero → QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A) (k n : TreeN)
    (htail : OmegaPrimitiveExteriorBound U A (eps (TreeN.succ k)))
    (hn : TreeN.PathLE (omegaSelectedSoftPrecisionIndex A k) n) :
    omegaEnergyBound TreeN.zero (fun v => U v + -omegaSelectedSoftStage U n v) (eps k) := by
  intro F hF
  have h := omegaSoftThreshold_error_bound U (eps n) (eps_nonneg n) A hA (eps (TreeN.succ k)) htail F hF
  have hb := add_le_add_right (eps (K := QStar) (TreeN.succ k)) (omegaSelectedSoftPrecisionIndex_later A k n hn)
  rw [eps_succ_add] at hb
  exact le_trans h hb

theorem omegaSelectedSoftStage_eventually (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (hI : OmegaSelectedRationalIntrinsic root cs U) :
    ∀ k : TreeN, ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      omegaEnergyBound TreeN.zero (fun v => U v + -omegaSelectedSoftStage U n v) (eps k) := by
  intro k
  obtain ⟨A,hA,htail⟩ := hI.2.2.2 (TreeN.succ k)
  exact ⟨omegaSelectedSoftPrecisionIndex A k, fun n hn => omegaSelectedSoftStage_error U A hA k n htail hn⟩

def omegaSelectedSoftStage_modulus (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero)) (k : TreeN) : TreeN :=
  omegaSelectedSoftPrecisionIndex (cuts (TreeN.succ k)) k

def omegaSelectedSoftTracked (root : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (hI : OmegaSelectedRationalIntrinsic root cs U)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero)) (hA : ∀ k, NodupL (cuts k))
    (htail : ∀ k, OmegaPrimitiveExteriorBound U (cuts k) (eps k)) : OmegaTrackedRationalEnergyData where
  potential := omegaSelectedSoftStage U
  modulus := fun k => omegaSelectedSoftStage_modulus cuts (TreeN.succ (TreeN.succ k))
  cauchy := by
    intro k n m hn hm
    let l := TreeN.succ (TreeN.succ k)
    exact omegaSelectedDense_pairBound U (omegaSelectedSoftStage U n) (omegaSelectedSoftStage U m) k
      (omegaSelectedSoftStage_error U (cuts (TreeN.succ l)) (hA _) l n (htail _) hn)
      (omegaSelectedSoftStage_error U (cuts (TreeN.succ l)) (hA _) l m (htail _) hm)
  bounded := fun n => omegaFiniteSelectedVariation_bounded root cs _ (omegaSelectedSoftStage_selected root cs hcs U hI n)

theorem omegaSelectedSoftTracked_limit_identified (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (hI : OmegaSelectedRationalIntrinsic root cs U)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero)) (hA : ∀ k, NodupL (cuts k))
    (htail : ∀ k, OmegaPrimitiveExteriorBound U (cuts k) (eps k)) :
    omegaTrackedRationalLimit (omegaSelectedSoftTracked root cs hcs U hI cuts hA htail) anchor =
      omegaPinnedRationalPotential anchor U hU := by
  symm
  apply omegaTrackedRationalLimit_unique_strong
  intro k
  refine ⟨omegaSelectedSoftStage_modulus cuts k, ?_⟩
  intro n hn F hF
  change omegaRealEnergyOn (fun v => (omegaPinnedRationalPotential anchor U hU).potential v +
      -(omegaPinnedRationalPotential anchor (omegaSelectedSoftStage U n)
        (omegaFiniteSelectedVariation_bounded root cs _ (omegaSelectedSoftStage_selected root cs hcs U hI n))).potential v) F ≤ _
  rw [omegaRationalPinnedDifference_energy]
  exact TreeR.ofQ_le_ofQ (omegaSelectedSoftStage_error U (cuts (TreeN.succ k)) (hA _) k n (htail _) hn F hF)

end Rootless
end LocalStar
