import Rootless_Global.G490RealSectorGreenIdentity
import Rootless_Global.G437CommonHaarCut
import Rootless_Global.G408RealSharpNullCapacity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaEqualDepthPrefix_suffix_unique {α : Type} (u v : Word α) :
    ∀ s t : Word α, Word.depth s = Word.depth t → appL s u = appL t v → u = v := by
  intro s
  induction s with
  | nil =>
    intro t hd he
    cases t with
    | nil => exact he
    | cons c t => exact (TreeN.succ_ne_zero _ hd.symm).elim
  | cons c s ih =>
    intro t hd he
    cases t with
    | nil => exact (TreeN.succ_ne_zero _ hd).elim
    | cons d t => exact ih t (TreeN.succ_injective hd) (List.cons.inj he).2

theorem omegaEqualDepth_suffix_unique {α : Type} (s t u v : Word α)
    (hd : Word.depth u = Word.depth v) (he : appL s u = appL t v) : u = v := by
  have hp : Word.depth s = Word.depth t := by
    have h := congrArg Word.depth he
    rw [WordAlg.depth_appL,WordAlg.depth_appL,hd] at h
    exact TreeN.add_right_cancel h
  exact omegaEqualDepthPrefix_suffix_unique u v s t hp he

theorem omegaNodup_bindL_on {α β : Type} (L : List α) (f : α → List β)
    (hL : NodupL L) (hf : ∀ a, InL a L → NodupL (f a))
    (hd : ∀ a b, InL a L → InL b L → ∀ e, InL e (f a) → InL e (f b) → a = b) : NodupL (bindL f L) := by
  induction L with
  | nil => exact trivial
  | cons a L ih =>
    apply nodup_appL_of_disj (f a) (bindL f L) (hf a (Or.inl rfl))
      (ih hL.2 (fun b hb => hf b (Or.inr hb)) (fun b c hb hc => hd b c (Or.inr hb) (Or.inr hc)))
    intro e he h
    obtain ⟨b,hb,hbe⟩ := (inL_bindL_iff f L e).mp h
    have hab := hd a b (Or.inl rfl) (Or.inr hb) e he hbe
    exact hL.1 (by rw [hab]; exact hb)

def omegaRealSectorLevelWindows (q : TreeN) (root : OmegaNode TreeN.zero) (n k : TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  bindL (fun w => omegaSectorWindowEdges q TreeN.zero (omegaSelectedWordNode TreeN.zero root w) TreeN.zero k) (omegaSectorWords q n)

theorem omegaRealSectorLevelWindows_nodup (q : TreeN) (root : OmegaNode TreeN.zero) (n k : TreeN) : NodupL (omegaRealSectorLevelWindows q root n k) := by
  unfold omegaRealSectorLevelWindows
  apply omegaNodup_bindL_on _ _ (omegaSectorWords_nodup q n)
  · intro w _
    exact omegaSectorWindowEdges_nodup q TreeN.zero _ TreeN.zero k
  · intro u v hu₀ hv₀ e hu hv
    obtain ⟨s,c,_,hs⟩ := omegaSectorEdgeCut_member TreeN.zero (omegaSelectedWordNode TreeN.zero root u) q _ e
      (omegaSectorWindowEdges_in_cut q TreeN.zero _ TreeN.zero k e hu)
    obtain ⟨t,d,_,ht⟩ := omegaSectorEdgeCut_member TreeN.zero (omegaSelectedWordNode TreeN.zero root v) q _ e
      (omegaSectorWindowEdges_in_cut q TreeN.zero _ TreeN.zero k e hv)
    rw [omegaHaarRebaseEdge] at hs ht
    have he := (omegaSelectedPrimitiveEdge_injective TreeN.zero root (appL s u) (appL t v) c d (hs.symm.trans ht)).1
    exact omegaEqualDepth_suffix_unique s t u v ((omegaSectorWords_depth q n u hu₀).trans (omegaSectorWords_depth q n v hv₀).symm) he

theorem omegaRealSectorLevel_null_capacity (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) < natCast q + -𝟙) (root : OmegaNode TreeN.zero)
    (V : OmegaNode TreeN.zero → TreeR QStar) (hn : OmegaSelectedRealMeanSquareNull root q V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M) (n : TreeN) :
    SComplex.sumRL (omegaSectorWords q n) (fun w => V (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w)) ≤
      TreeR.ofQ (inv (natCast q + -𝟙)) * M := by
  let L := omegaSectorWords q n
  let a := fun w : Word (Child q) => omegaSelectedWordNode TreeN.zero root w
  let C := TreeR.ofQ (inv (natCast q + -(𝟙 : QStar)))
  let D := fun k w => V (a w) + -omegaRealCylinderMean q k (fun t => V (omegaSelectedWordNode TreeN.zero (a w) t))
  have hd (w : Word (Child q)) : TreeR.ConvergesTo (fun k => D k w) (V (a w)) := by
    have h := TreeR.converges_add (omegaRealConverges_constant (V (a w)))
      (TreeR.converges_neg (omegaSelectedRealNull_mean_converges q hq (a w) V (omegaSelectedRealMeanSquareNull_local root q hq V hn w)))
    rw [neg_zero,add_zero] at h
    exact h
  apply omegaConverges_le_of_pointwise _ _ _ _ (omegaRealListSum_converges L (fun k w => D k w * D k w)
    (fun w => V (a w) * V (a w)) (fun w _ => TreeR.converges_mul (hd w) (hd w))) (omegaRealConverges_constant (C*M))
  intro k
  let F := omegaRealSectorLevelWindows q root n k
  let W := fun w => omegaSectorWindowEdges q TreeN.zero (a w) TreeN.zero k
  have hweight : TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero k) ≤ C := by
    have h := omegaSectorWindowWeight_bound q hq hp TreeN.zero k
    have hz : omegaSectorCylinderWeight q TreeN.zero = 𝟙 := inv_one
    rw [hz,one_mul] at h
    exact TreeR.ofQ_le_ofQ h
  have he := SComplex.sumRL_le L (f := fun w => D k w * D k w)
    (g := fun w => C * omegaRealEnergyOn V (W w)) (by
      intro w _
      have h := omegaRealCylinder_rootMean_local_bound q hq (a w) V k
      have h' := TreeR.mul_le_mul_of_nonneg_left (omegaRealEnergyOn_nonneg V (W w)) hweight
      rw [mul_comm (omegaRealEnergyOn V (W w)) (TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero k)),mul_comm (omegaRealEnergyOn V (W w)) C] at h'
      exact TreeR.le_trans h h')
  rw [SComplex.sumRL_mul_left] at he
  have hw : SComplex.sumRL L (fun w => omegaRealEnergyOn V (W w)) = omegaRealEnergyOn V F := by
    unfold omegaRealEnergyOn
    exact (SComplex.sumRL_bindL W (omegaRealEdgeCost V) L).symm
  rw [hw] at he
  exact TreeR.le_trans he (TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt (inv_pos hp))) (hM F (omegaRealSectorLevelWindows_nodup q root n k)))

end Rootless
end LocalStar
