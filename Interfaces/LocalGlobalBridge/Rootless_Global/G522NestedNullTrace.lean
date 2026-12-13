import Rootless_Global.G521HaarTransferComposition
import Rootless_Global.G491RealSectorLevelCapacity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealSectorLevel_square_embedding (q r n : TreeN) (root : OmegaNode TreeN.zero)
    (i : Child q → Child r) (hi : ∀ c, (i c).idx = c.idx)
    (V : OmegaNode TreeN.zero → TreeR QStar) :
    SComplex.sumRL (omegaSectorWords q n) (fun w => V (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w)) ≤
    SComplex.sumRL (omegaSectorWords r n) (fun w => V (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w)) := by
  let A := mapL (ArityEmbedding.mapWord i) (omegaSectorWords q n)
  let f := fun w : Word (Child r) => V (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w)
  have hinj : ∀ a c : Child q, i a = i c → a = c := by
    intro a c h
    apply Child.ext
    have he := congrArg Child.idx h
    rw [hi a,hi c] at he
    exact he
  have hA : NodupL A := sectorNodupMap _ _ (fun a c h => ArityEmbedding.mapWord_injective hinj h) (omegaSectorWords_nodup q n)
  have hAB : ∀ w, InL w A → InL w (omegaSectorWords r n) := by
    intro w hw
    obtain ⟨v,hv,he⟩ := inL_mapL_inv hw
    have hd : Word.depth w = n := by
      rw [he,ArityEmbedding.depth_mapWord,omegaSectorWords_depth q n v hv]
    have hm := omegaSectorWords_complete r w
    rw [hd] at hm
    exact hm
  have h := SComplex.sumRL_le_of_subset hA (omegaSectorWords_nodup r n) hAB (fun w _ => omegaReal_square_nonneg (V (omegaSelectedWordNode TreeN.zero root w)))
  change SComplex.sumRL (mapL (ArityEmbedding.mapWord i) (omegaSectorWords q n)) f ≤ SComplex.sumRL (omegaSectorWords r n) f at h
  rw [omegaRealSum_map] at h
  have he : (fun w : Word (Child q) => f (ArityEmbedding.mapWord i w)) =
      fun w => V (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w) := by
    funext w
    dsimp only [f]
    rw [omegaSelectedWordNode_embedding TreeN.zero root q r i hi w]
  rw [he] at h
  exact h

theorem omegaSelectedRealMeanSquareNull_nested (b r : TreeN) (root : OmegaNode TreeN.zero)
    (hr : (𝟘 : QStar) < natCast r) (hposr : (𝟘 : QStar) < natCast r + -𝟙)
    (i : Child (TreeN.succ (TreeN.succ b)) → Child r) (hi : ∀ c, (i c).idx = c.idx)
    (V : OmegaNode TreeN.zero → TreeR QStar) (hn : OmegaSelectedRealMeanSquareNull root r V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M) :
    OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V := by
  let q := TreeN.succ (TreeN.succ b)
  let C := TreeR.ofQ (inv (natCast r + -(𝟙 : QStar))) * M
  intro k
  obtain ⟨B,hB⟩ := TreeR.archimedean C
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps (natCast B) (natCast_nonneg (K := QStar) B) k
  refine ⟨j,?_⟩
  intro n hn'
  have hsum := TreeR.le_trans (omegaRealSectorLevel_square_embedding q r n root i hi V)
    (omegaRealSectorLevel_null_capacity r hr hposr root V hn M hM n)
  have hsum' := TreeR.le_trans hsum (TreeR.le_of_lt hB)
  unfold omegaRealCylinderPair
  have h := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q (natCast_pos (TreeN.zero_lt_succ _)) n)) hsum'
  change _ ≤ TreeR.ofQ (omegaSectorCylinderWeight q n) * TreeR.ofQ (natCast B) at h
  rw [← TreeR.ofQ_mul] at h
  apply TreeR.le_trans h
  apply TreeR.ofQ_le_ofQ
  have hw : omegaSectorCylinderWeight q n ≤ eps (K := QStar) n := by
    change omegaSectorCylinderWeight (TreeN.succ (TreeN.succ b)) n ≤ eps n
    rw [omegaSectorCylinderWeight_decay]
    exact omegaNoteBranching_decay_le_eps b n
  have hw' := TOField.le_trans hw (eps_le_eps (K := QStar) hn')
  rw [mul_comm (omegaSectorCylinderWeight q n) (natCast B)]
  exact TOField.le_trans (TOField.mul_le_mul_of_nonneg_left (natCast_nonneg (K := QStar) B) hw') hj

theorem omegaRealCylinderTrace_of_nullDifference {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (U W : OmegaNode TreeN.zero → TreeR QStar)
    (x : OmegaHaarCompletion q hq) (hU : OmegaRealCylinderTraceOf hq root U x)
    (hn : OmegaSelectedRealMeanSquareNull root q (fun v => W v + -U v)) :
    OmegaRealCylinderTraceOf hq root W x := by
  have h := omegaRealCylinderTrace_add_null hq root U (fun v => W v + -U v) x hU hn
  have he : (fun v => U v + (W v + -U v)) = W := by
    funext v
    rw [add_left_comm,add_neg_cancel,add_zero]
  rw [he] at h
  exact h

end Rootless
end LocalStar
