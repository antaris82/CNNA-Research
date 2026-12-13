import Rootless_Global.G491RealSectorLevelCapacity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealListProduct_young {α : Type} (L : List α) (f g : α → TreeR QStar)
    (r s : TreeR QStar) (hr : 𝟘 ≤ r) (hrs : r*s = 𝟙) :
    𝟘 ≤ r * SComplex.sumRL L (fun a => f a*f a) + s * SComplex.sumRL L (fun a => g a*g a) +
      omegaRealTwo * SComplex.sumRL L (fun a => f a*g a) := by
  have h : 𝟘 ≤ SComplex.sumRL L (fun a => r*(f a*f a) + s*(g a*g a) + omegaRealTwo*(f a*g a)) := by
    apply SComplex.sumRL_nonneg
    intro a _
    exact omegaRealYoung_lower r s (f a) (g a) hr hrs
  rw [SComplex.sumRL_add,SComplex.sumRL_add,SComplex.sumRL_mul_left,SComplex.sumRL_mul_left,SComplex.sumRL_mul_left] at h
  exact h

theorem omegaRealListProduct_close_zero {α : Type} (L : List α) (f g : α → TreeR QStar)
    (r s : TreeR QStar) (hr : 𝟘 ≤ r) (hrs : r*s = 𝟙) (e : QStar)
    (hb : r * SComplex.sumRL L (fun a => f a*f a) + s * SComplex.sumRL L (fun a => g a*g a) ≤ TreeR.ofQ e) :
    TreeR.RClose (omegaRealTwo * SComplex.sumRL L (fun a => f a*g a)) 𝟘 e := by
  let A := r * SComplex.sumRL L (fun a => f a*f a) + s * SComplex.sumRL L (fun a => g a*g a)
  let B := omegaRealTwo * SComplex.sumRL L (fun a => f a*g a)
  have h₁ : 𝟘 ≤ A+B := omegaRealListProduct_young L f g r s hr hrs
  have h₂ := omegaRealListProduct_young L f (fun a => -g a) r s hr hrs
  have he₁ : SComplex.sumRL L (fun a => -g a * -g a) = SComplex.sumRL L (fun a => g a*g a) := by
    apply SComplex.sumRL_congr
    intro a _
    rw [neg_mul_neg]
  have he₂ : SComplex.sumRL L (fun a => f a * -g a) = -SComplex.sumRL L (fun a => f a*g a) := by
    rw [← SComplex.sumRL_neg]
    apply SComplex.sumRL_congr
    intro a _
    rw [mul_neg]
  rw [he₁,he₂,mul_neg] at h₂
  change 𝟘 ≤ A + -B at h₂
  have hupper := TreeR.add_le_add_left B h₂
  rw [add_zero,← add_assoc,add_comm B A,add_assoc,add_neg_cancel,add_zero] at hupper
  constructor
  · rw [zero_add]
    exact TreeR.le_trans hupper hb
  · exact TreeR.le_trans h₁ (by rw [add_comm A B]; exact TreeR.add_le_add_left B hb)

theorem omegaRealSectorIncomingSquares_succ (q n : TreeN) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    SComplex.sumRL (omegaSectorWords q (TreeN.succ n)) (fun w => omegaRealIncomingDrop U (omegaSelectedWordNode TreeN.zero root w) * omegaRealIncomingDrop U (omegaSelectedWordNode TreeN.zero root w)) =
      omegaRealEnergyOn U (omegaSectorLevelEdges TreeN.zero root q n) := by
  rw [omegaRealSectorWords_succ_sum]
  unfold omegaRealEnergyOn omegaSectorLevelEdges
  rw [SComplex.sumRL_bindL]
  apply SComplex.sumRL_congr
  intro w _
  rw [omegaRealSum_map]
  apply SComplex.sumRL_congr
  intro c _
  rw [omegaSelectedWordNode_cons,omegaRealIncomingDrop_step] <;> rfl

theorem omegaRealSectorCut_energy_step (q n : TreeN) (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q (TreeN.succ n)) =
      omegaRealEnergyOn U (omegaSectorLevelEdges TreeN.zero root q n) + omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n) := by
  exact SComplex.sumRL_appL (omegaRealEdgeCost U) _ _

theorem omegaRealSectorShell_small (q : TreeN) (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (E : TreeR QStar) (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n)) E) (k : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n → omegaRealEnergyOn U (omegaSectorLevelEdges TreeN.zero root q n) ≤ TreeR.ofQ (eps k) := by
  obtain ⟨N,hN⟩ := hc k
  refine ⟨N,?_⟩
  intro n hn
  have h := hE _ (omegaSectorEdgeCut_nodup TreeN.zero root q (TreeN.succ n))
  rw [omegaRealSectorCut_energy_step] at h
  have ht := TreeR.le_trans h (hN n hn).2
  have hh := TreeR.add_le_add_right (-omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n)) ht
  rw [add_assoc,add_neg_cancel,add_zero,add_right_comm,add_neg_cancel,zero_add] at hh
  exact hh

theorem omegaRealSectorBoundary_converges_zero (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) < natCast q + -𝟙) (root : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → TreeR QStar)
    (E M : TreeR QStar) (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n)) E)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M) (hn : OmegaSelectedRealMeanSquareNull root q V) :
    TreeR.ConvergesTo (omegaRealSectorBoundary q root U V) 𝟘 := by
  have hdouble : TreeR.ConvergesTo (fun n => omegaRealTwo * omegaRealSectorBoundary q root U V n) 𝟘 := by
    intro k
    let l := TreeN.succ k
    obtain ⟨B,hB⟩ := TreeR.archimedean (TreeR.ofQ (inv (natCast q + -(𝟙 : QStar))) * M)
    obtain ⟨i,hi⟩ := omegaRational_scaled_eps (natCast B) (natCast_nonneg (K := QStar) B) l
    let s : QStar := eps i
    let r : QStar := inv s
    have hs : 𝟘 < s := eps_pos i
    have hr : 𝟘 < r := inv_pos hs
    have hrs : r*s = 𝟙 := by rw [mul_comm,mul_inv_self (ne_zero_of_pos hs)]
    obtain ⟨j,hj⟩ := omegaRational_scaled_eps r (le_of_lt hr) l
    obtain ⟨N,hN⟩ := omegaRealSectorShell_small q root U E hE hc j
    refine ⟨TreeN.succ N,?_⟩
    intro n hn'
    cases n with
    | nil => cases hn'
    | cons c n =>
      cases c
      have hnn : TreeN.PathLE N n := by cases hn' with | succ_le _ _ h => exact h
      let f := fun w : Word (Child q) => omegaRealIncomingDrop U (omegaSelectedWordNode TreeN.zero root w)
      let g := fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)
      let L := omegaSectorWords q (TreeN.succ n)
      have hf : SComplex.sumRL L (fun w => f w*f w) ≤ TreeR.ofQ (eps j) := by
        dsimp only [L,f]
        rw [omegaRealSectorIncomingSquares_succ]
        exact hN n hnn
      have hg := omegaRealSectorLevel_null_capacity q hq hp root V hn M hM (TreeN.succ n)
      have hg' : SComplex.sumRL L (fun w => g w*g w) ≤ TreeR.ofQ (natCast B) := TreeR.le_trans hg (TreeR.le_of_lt hB)
      have hb₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt hr)) hf
      have hb₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt hs)) hg'
      rw [← TreeR.ofQ_mul] at hb₁ hb₂
      have hb₁' := TreeR.le_trans hb₁ (TreeR.ofQ_le_ofQ hj)
      have hb₂' := TreeR.le_trans hb₂ (TreeR.ofQ_le_ofQ (show s * natCast B ≤ eps l by rw [mul_comm]; exact hi))
      have hb := TreeR.add_le_add hb₁' hb₂'
      rw [← TreeR.ofQ_add,eps_succ_add] at hb
      exact omegaRealListProduct_close_zero L f g (TreeR.ofQ r) (TreeR.ofQ s) (TreeR.ofQ_le_ofQ (le_of_lt hr))
        (by rw [← TreeR.ofQ_mul,hrs,TreeR.ofQ_one]) (eps k) hb
  have h := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ)) hdouble
  have he : (fun n => TreeR.ofQ omegaHalfQ * (omegaRealTwo * omegaRealSectorBoundary q root U V n)) = omegaRealSectorBoundary q root U V :=
    funext (fun n => omegaRealHalf_two_mul _)
  rw [he,mul_zero] at h
  exact h

end Rootless
end LocalStar
