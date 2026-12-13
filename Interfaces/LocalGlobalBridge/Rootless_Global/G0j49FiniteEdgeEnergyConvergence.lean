import Rootless_Global.G0j48StrongToEdgewiseConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealConverges_constant (x : TreeR QStar) :
    TreeR.ConvergesTo (fun _ : TreeN => x) x := by
  intro k
  refine ⟨TreeN.zero, ?_⟩
  intro _ _
  exact TreeR.rclose_self x (eps (K := QStar) k) (eps_nonneg (K := QStar) k)

theorem omegaPinnedRealEdgewiseConverges_difference_drop
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealEdgewiseConverges V L)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop
        (fun v => L.potential v + -(V n).potential v) e) 𝟘 := by
  let a : TreeR QStar := omegaRealEdgeDrop L.potential e
  have hconst : TreeR.ConvergesTo (fun _ : TreeN => a) a :=
    omegaRealConverges_constant a
  have hneg := TreeR.converges_neg (h e)
  have hsum := TreeR.converges_add hconst hneg
  change TreeR.ConvergesTo
    (fun n => a + -omegaRealEdgeDrop (V n).potential e) (a + -a) at hsum
  have hz : a + -a = (𝟘 : TreeR QStar) := add_neg_cancel a
  rw [hz] at hsum
  have hf :
      (fun n => omegaRealEdgeDrop
        (fun v => L.potential v + -(V n).potential v) e) =
      (fun n => a + -omegaRealEdgeDrop (V n).potential e) := by
    funext n
    exact omegaRealEdgeDrop_sub L.potential (V n).potential e
  rw [hf]
  exact hsum

theorem omegaPinnedRealEdgewiseConverges_difference_cost
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealEdgewiseConverges V L)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeCost
        (fun v => L.potential v + -(V n).potential v) e) 𝟘 := by
  have hd := omegaPinnedRealEdgewiseConverges_difference_drop V L h e
  have hmul := TreeR.converges_mul hd hd
  rw [zero_mul] at hmul
  change TreeR.ConvergesTo
    (fun n => omegaRealEdgeDrop
      (fun v => L.potential v + -(V n).potential v) e *
      omegaRealEdgeDrop
        (fun v => L.potential v + -(V n).potential v) e) 𝟘
  exact hmul

theorem omegaPinnedRealEdgewiseConverges_difference_energyOn
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealEdgewiseConverges V L)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo
      (fun n => omegaRealEnergyOn
        (fun v => L.potential v + -(V n).potential v) F) 𝟘 := by
  induction F with
  | nil =>
      change TreeR.ConvergesTo (fun _ : TreeN => (𝟘 : TreeR QStar)) 𝟘
      exact omegaRealConverges_constant 𝟘
  | cons e es ih =>
      have hsum := TreeR.converges_add
        (omegaPinnedRealEdgewiseConverges_difference_cost V L h e) ih
      have hz : (𝟘 : TreeR QStar) + 𝟘 = 𝟘 := zero_add _
      rw [hz] at hsum
      change TreeR.ConvergesTo
        (fun n => omegaRealEdgeCost
          (fun v => L.potential v + -(V n).potential v) e +
          omegaRealEnergyOn
            (fun v => L.potential v + -(V n).potential v) es) 𝟘
      exact hsum

def OmegaPinnedRealFiniteEdgeEnergyConverges
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) : Prop :=
  ∀ F : List (OmegaOrientedEdge TreeN.zero),
    TreeR.ConvergesTo
      (fun n => omegaRealEnergyOn
        (fun v => L.potential v + -(V n).potential v) F) 𝟘

theorem omegaPinnedRealEdgewiseConverges_finiteEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealEdgewiseConverges V L) :
    OmegaPinnedRealFiniteEdgeEnergyConverges V L := by
  intro F
  exact omegaPinnedRealEdgewiseConverges_difference_energyOn V L h F

theorem omegaPinnedRealFiniteEdgeEnergyConverges_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealFiniteEdgeEnergyConverges V L) :
    OmegaPinnedRealEdgewiseConverges V L := by
  intro e k
  obtain ⟨N, hN⟩ := h [e] (k + k)
  refine ⟨N, ?_⟩
  intro n hn
  let a : TreeR QStar := omegaRealEdgeDrop L.potential e
  let b : TreeR QStar := omegaRealEdgeDrop (V n).potential e
  let r : TreeR QStar := TreeR.ofQ (eps (K := QStar) k)
  have hbound :
      omegaRealEnergyOn
        (fun v => L.potential v + -(V n).potential v) [e] ≤
        TreeR.ofQ (eps (K := QStar) (k + k)) := by
    have ht := (hN n hn).1
    rw [zero_add] at ht
    exact ht
  have hs : (a + -b) * (a + -b) ≤ r * r := by
    rw [omegaRealEnergyOn_singleton] at hbound
    unfold omegaRealEdgeCost at hbound
    rw [omegaRealEdgeDrop_sub] at hbound
    change (a + -b) * (a + -b) ≤
      TreeR.ofQ (eps (K := QStar) (k + k)) at hbound
    rw [eps_add k k, TreeR.ofQ_mul] at hbound
    exact hbound
  have hr : (𝟘 : TreeR QStar) < r := by
    change TreeR.ofQ (𝟘 : QStar) < TreeR.ofQ (eps (K := QStar) k)
    exact TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) k)
  obtain ⟨hupper, hneg⟩ := omegaReal_square_le_two_sided (a + -b) r hr hs
  have hL : a ≤ b + r := by
    have ht := TreeR.add_le_add_right b hupper
    rw [add_assoc, neg_add_cancel, add_zero, add_comm r b] at ht
    exact ht
  have hV : b ≤ a + r := by
    rw [CRing.neg_sub' b a] at hneg
    have ht := TreeR.add_le_add_right a hneg
    rw [add_assoc, neg_add_cancel, add_zero, add_comm r a] at ht
    exact ht
  exact ⟨hV, hL⟩

theorem omegaPinnedRealFiniteEdgeEnergyConverges_iff_edgewise
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaPinnedRealFiniteEdgeEnergyConverges V L ↔
      OmegaPinnedRealEdgewiseConverges V L := by
  constructor
  · exact omegaPinnedRealFiniteEdgeEnergyConverges_edgewise V L
  · exact omegaPinnedRealEdgewiseConverges_finiteEnergy V L

theorem omegaPinnedRealStrongConverges_finiteEnergy
    {anchor : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier anchor)
    (L : OmegaPinnedRealEnergyCarrier anchor)
    (h : OmegaPinnedRealStrongConverges V L) :
    OmegaPinnedRealFiniteEdgeEnergyConverges V L :=
  omegaPinnedRealEdgewiseConverges_finiteEnergy V L
    (omegaPinnedRealStrongConverges_edgewise V L h)

theorem omegaPinnedRealFiniteEdgeEnergyConverges_rebase
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (L : OmegaPinnedRealEnergyCarrier a)
    (h : OmegaPinnedRealFiniteEdgeEnergyConverges V L)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealFiniteEdgeEnergyConverges
      (fun n => omegaPinnedRealRebase (V n) b)
      (omegaPinnedRealRebase L b) := by
  intro F
  have hf :
      (fun n => omegaRealEnergyOn
        (fun v => (omegaPinnedRealRebase L b).potential v +
          -(omegaPinnedRealRebase (V n) b).potential v) F) =
      (fun n => omegaRealEnergyOn
        (fun v => L.potential v + -(V n).potential v) F) := by
    funext n
    exact omegaPinnedRealRebase_difference_energyOn L (V n) b F
  rw [hf]
  exact h F

theorem omegaTrackedRationalLimit_finiteEnergyConverges
    (T : OmegaTrackedRationalEnergyData)
    (anchor : OmegaNode TreeN.zero) :
    OmegaPinnedRealFiniteEdgeEnergyConverges
      (omegaTrackedRationalStage T anchor)
      (omegaTrackedRationalLimit T anchor) :=
  omegaPinnedRealStrongConverges_finiteEnergy _ _
    (omegaTrackedRationalLimit_strongConverges T anchor)

end Rootless
end LocalStar
