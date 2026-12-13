import Rootless_Global.G493RealSectorGlobalOrthogonality

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaConverges_ge_of_eventual_bound (f : TreeN → TreeR QStar) (L B : TreeR QStar)
    (hf : TreeR.ConvergesTo f L) (N : TreeN) (h : ∀ n, TreeN.PathLE N n → B ≤ f n) : B ≤ L := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨M,hM⟩ := hf k
  exact TreeR.le_trans (h (TreeN.maxN N M) (TreeN.le_maxN_left N M))
    (hM (TreeN.maxN N M) (TreeN.le_maxN_right N M)).1

theorem omegaRealSectorCross_cover_converges (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ b)) (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
    (U V : OmegaNode TreeN.zero → TreeR QStar) (E M : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n)) E)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b))
    (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M) (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ b) V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaRealSectorCoverProbe (TreeN.succ b) root F n) U V) 𝟘 := by
  let q := TreeN.succ b
  obtain ⟨D,hD⟩ := omegaRealSectorCoverProbe_cross_eventual (TreeN.succ b) root U V E hE hc F
  intro k
  obtain ⟨N,hN⟩ := omegaRealSectorCutCross_null b root hq hp U V E M hE hc hK hM hn k
  refine ⟨TreeN.maxN D N,?_⟩
  intro n hn'
  dsimp only
  rw [hD n (TreeN.le_of_maxN_le_left hn')]
  exact hN n (TreeN.le_of_maxN_le_right hn')

theorem omegaRealVariation_bound_of_competitor (U V : OmegaNode TreeN.zero → TreeR QStar) (E M : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn V F ≤ omegaRealTwo * M + omegaRealTwo * E := by
  have he : V = fun v => (U v + V v) + -U v := by
    funext v
    rw [add_right_comm,add_neg_cancel,zero_add]
  have h := omegaRealEnergyOn_triangle (fun v => U v + V v) (fun v => -U v) F
  rw [← he,omegaRealEnergyOn_neg] at h
  exact TreeR.le_trans h (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hM F hF))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hE F hF)))

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ b)) (hp : (𝟘 : QStar) < natCast (TreeN.succ b) + -𝟙)
variable (U V : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar)
variable (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
variable (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n)) E)
variable (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b))
variable (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ b) V)
include hq hp hE hc hK hn

theorem omegaRealSectorDirichlet_lower (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    E + omegaRealEnergyOn V F ≤ M := by
  let q := TreeN.succ b
  let C := fun n => omegaSectorEdgeCut TreeN.zero root q n
  let G := fun n => omegaRealSectorCoverProbe q root F n
  have hx := omegaRealSectorCross_cover_converges b root hq hp U V E _ hE hc hK
    (omegaRealVariation_bound_of_competitor U V E M hE hM) hn F
  have hlim := TreeR.converges_add (TreeR.converges_add hc (omegaRealConverges_constant (omegaRealEnergyOn V F)))
    (TreeR.converges_mul (omegaRealConverges_constant omegaRealTwo) hx)
  rw [mul_zero,add_zero] at hlim
  apply omegaConverges_le_of_eventual_bound _ _ _ hlim TreeN.zero
  intro n _
  have hG := omegaRealSectorCoverProbe_nodup q root F hF n
  have hU := omegaRealEnergyOn_cover_le U (C n) (G n) (omegaSectorEdgeCut_nodup _ _ _ _) hG
    (omegaRealSectorCoverProbe_contains_cut q root F n)
  have hV := omegaRealEnergyOn_cover_le V F (G n) hF hG (omegaRealSectorCoverProbe_contains q root F n)
  have h := TreeR.add_le_add_right (omegaRealTwo * omegaRealPrimitiveCross (G n) U V) (TreeR.add_le_add hU hV)
  rw [← omegaRealEnergyOn_polarize] at h
  exact TreeR.le_trans h (hM (G n) hG)

theorem omegaRealSectorDirichlet_upper (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => U v + V v) F ≤ E + M := by
  let q := TreeN.succ b
  let G := fun n => omegaRealSectorCoverProbe q root F n
  have hx := omegaRealSectorCross_cover_converges b root hq hp U V E M hE hc hK hM hn F
  have hlim := TreeR.converges_add (omegaRealConverges_constant (E+M)) (TreeR.converges_mul (omegaRealConverges_constant omegaRealTwo) hx)
  rw [mul_zero,add_zero] at hlim
  apply omegaConverges_ge_of_eventual_bound _ _ _ hlim TreeN.zero
  intro n _
  have hG := omegaRealSectorCoverProbe_nodup q root F hF n
  have h := omegaRealEnergyOn_cover_le (fun v => U v + V v) F (G n) hF hG (omegaRealSectorCoverProbe_contains q root F n)
  rw [omegaRealEnergyOn_polarize (G n) U V] at h
  exact TreeR.le_trans h (TreeR.add_le_add_right _ (TreeR.add_le_add (hE (G n) hG) (hM (G n) hG)))

theorem omegaRealSectorDirichlet_exact (M : TreeR QStar) (hM : TreeR.IsLUB (OmegaRealSampleEnergySet V) M) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => U v + V v)) (E+M) := by
  constructor
  · intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    exact omegaRealSectorDirichlet_upper b root hq hp U V E hE hc hK hn M (fun G hG => hM.1 _ ⟨G,hG,rfl⟩) F hF
  · intro B hB
    rw [add_comm]
    apply omegaReal_add_le_of_le_sub
    apply hM.2
    intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    apply omegaReal_le_sub_of_add_le
    rw [add_comm]
    exact omegaRealSectorDirichlet_lower b root hq hp U V E hE hc hK hn B (fun G hG => hB _ ⟨G,hG,rfl⟩) F hF

theorem omegaRealSectorDirichlet_unique (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ E) :
    ∀ v, V v = 𝟘 := by
  apply omegaRealZeroEnergy_meanSquareNull_zero _ hq root V _ hn
  intro F hF
  have h := omegaRealSectorDirichlet_lower b root hq hp U V E hE hc hK hn E hM F hF
  have hh := TreeR.add_le_add_left (-E) h
  rw [← add_assoc,neg_add_cancel,zero_add] at hh
  exact hh

end

end Rootless
end LocalStar
