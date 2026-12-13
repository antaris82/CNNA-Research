import Rootless_Global.G397RealCylinderNull
import Rootless_Global.G399LocalNullTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealSum_map {α β : Type} (g : α → β) (f : β → TreeR QStar) :
    (l : List α) → SComplex.sumRL (mapL g l) f = SComplex.sumRL l (fun x => f (g x))
  | [] => rfl
  | x :: l => by
    change f (g x) + SComplex.sumRL (mapL g l) f = f (g x) + SComplex.sumRL l (fun x => f (g x))
    rw [omegaRealSum_map g f l]

theorem omegaRealCylinderSuffix_sum_le (q k : TreeN) (u : Word (Child q))
    (f : Word (Child q) → TreeR QStar) (hf : ∀ w, 𝟘 ≤ f w) :
    SComplex.sumRL (omegaSectorWords q k) (fun w => f (appL w u)) ≤
      SComplex.sumRL (omegaSectorWords q (k + Word.depth u)) f := by
  let A := mapL (fun w => appL w u) (omegaSectorWords q k)
  let B := omegaSectorWords q (k + Word.depth u)
  have hA : NodupL A := sectorNodupMap _ _ (fun a b h => WordAlg.appL_right_cancel h) (omegaSectorWords_nodup q k)
  have hAB : ∀ w, InL w A → InL w B := by
    intro w hw
    obtain ⟨v,hv,he⟩ := inL_mapL_inv hw
    have hd : Word.depth w = k + Word.depth u := by
      rw [he, WordAlg.depth_appL, omegaSectorWords_depth q k v hv]
    have hm := omegaSectorWords_complete q w
    rw [hd] at hm
    exact hm
  have h := SComplex.sumRL_le_of_subset hA (omegaSectorWords_nodup _ _) hAB (fun w _ => hf w)
  change SComplex.sumRL (mapL (fun w => appL w u) (omegaSectorWords q k)) f ≤ _ at h
  rw [omegaRealSum_map] at h
  exact h

theorem omegaRealCylinderPair_suffix_le (q k : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (f : Word (Child q) → TreeR QStar) :
    omegaRealCylinderPair q k (fun w => f (appL w u)) (fun w => f (appL w u)) ≤
      TreeR.ofQ (omegaWordLevelCount q (Word.depth u)) *
        omegaRealCylinderPair q (k + Word.depth u) f f := by
  unfold omegaRealCylinderPair
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q hq k))
    (omegaRealCylinderSuffix_sum_le q k u (fun w => f w * f w) (fun w => omegaReal_square_nonneg (f w)))
  rw [omegaCylinderWeight_suffix q k (Word.depth u) hq, TreeR.ofQ_mul] at h
  rw [omegaCylinderWeight_suffix q k (Word.depth u) hq, TreeR.ofQ_mul]
  simp only [mul_assoc] at h ⊢
  exact h

theorem omegaSelectedRealMeanSquareNull_local (root : OmegaNode TreeN.zero) (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaSelectedRealMeanSquareNull root q U) (u : Word (Child q)) :
    OmegaSelectedRealMeanSquareNull (omegaSelectedWordNode TreeN.zero root u) q U := by
  intro k
  let C := omegaWordLevelCount q (Word.depth u)
  obtain ⟨j,hj⟩ := omegaRational_scaled_eps C (le_of_lt (omegaCylinderLevelCount_pos q _ hq)) k
  obtain ⟨N,hN⟩ := h j
  refine ⟨N,?_⟩
  intro n hn
  let f : Word (Child q) → TreeR QStar := fun w => U (omegaSelectedWordNode TreeN.zero root w)
  have hs := omegaRealCylinderPair_suffix_le q n hq u f
  have he : (fun w => f (appL w u)) = (fun w => U (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero root u) w)) := by
    funext w
    dsimp only [f]
    rw [omegaSelectedWordNode_appL]
  rw [he] at hs
  have hb := hN (n+Word.depth u) (TreeN.le_trans hn (TreeN.le_add n (Word.depth u)))
  have hc := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (K := QStar) (le_of_lt (omegaCylinderLevelCount_pos q (Word.depth u) hq))) hb
  rw [← TreeR.ofQ_mul] at hc
  exact TreeR.le_trans hs (TreeR.le_trans hc (TreeR.ofQ_le_ofQ hj))

end Rootless
end LocalStar
