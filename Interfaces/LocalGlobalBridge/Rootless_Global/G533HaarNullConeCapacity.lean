import Rootless_Global.G532HaarConeCofinality
import Rootless_Global.G408RealSharpNullCapacity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealNull_selectedNode_square (q : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (V : OmegaNode TreeN.zero → TreeR QStar) (hn : OmegaSelectedRealMeanSquareNull root q V)
    (M : QStar) (hM : 𝟘 ≤ M) (hb : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ TreeR.ofQ M)
    (w : Word (Child q)) :
    V (omegaSelectedWordNode TreeN.zero root w) * V (omegaSelectedWordNode TreeN.zero root w) ≤
      TreeR.ofQ (inv (natCast q + -𝟙) * M) :=
  omegaRealNull_root_square_budget q hq hp _ V (omegaSelectedRealMeanSquareNull_local root q hq V hn w) M hM
    (fun n => hb _ (omegaSectorWindowEdges_nodup q TreeN.zero _ TreeN.zero n))

theorem omegaRealNull_selectedEdge_square (q : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (V : OmegaNode TreeN.zero → TreeR QStar) (hn : OmegaSelectedRealMeanSquareNull root q V)
    (M : QStar) (hM : 𝟘 ≤ M) (hb : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ TreeR.ofQ M)
    (w : Word (Child q)) (c : Child q) :
    omegaRealEdgeCost V (omegaSelectedPrimitiveEdge TreeN.zero root w c) ≤
      TreeR.ofQ ((𝟙 + 𝟙) * (inv (natCast q + -𝟙) * M) + (𝟙 + 𝟙) * (inv (natCast q + -𝟙) * M)) := by
  let a := V (omegaSelectedWordNode TreeN.zero root w)
  let d := V (omegaSelectedWordNode TreeN.zero root (c :: w))
  have ha := omegaRealNull_selectedNode_square q root hq hp V hn M hM hb w
  have hd := omegaRealNull_selectedNode_square q root hq hp V hn M hM hb (c :: w)
  have h := omegaReal_square_triangle a (-d)
  rw [neg_mul_neg] at h
  have ht := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hd)
  have he := TreeR.le_trans h ht
  have htwo : omegaRealTwo = TreeR.ofQ ((𝟙 : QStar) + 𝟙) := by
    unfold omegaRealTwo
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
  rw [htwo,← TreeR.ofQ_mul,← TreeR.ofQ_add] at he
  change omegaRealEdgeCost V (omegaSelectedPrimitiveEdge TreeN.zero root w c) ≤ _
  exact he

theorem omegaRealSum_constant_count {α : Type} (F : List α) (a : QStar) :
    sumL F (fun _ => a) = natCast (countL F) * a := by
  induction F with
  | nil => exact (zero_mul a).symm
  | cons e F ih =>
    change a + sumL F (fun _ => a) = (𝟙 + natCast (countL F)) * a
    rw [ih,right_distrib,one_mul]

theorem omegaRealNull_cutProbe_bound (q : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (V : OmegaNode TreeN.zero → TreeR QStar) (hn : OmegaSelectedRealMeanSquareNull root q V)
    (M : QStar) (hM : 𝟘 ≤ M) (hb : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ TreeR.ofQ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN)
    (hF : ∀ e, InL e F → InL e (omegaSectorEdgeCut TreeN.zero root q n)) :
    omegaRealEnergyOn V F ≤ TreeR.ofQ (natCast (countL F) *
      ((𝟙 + 𝟙) * (inv (natCast q + -𝟙) * M) + (𝟙 + 𝟙) * (inv (natCast q + -𝟙) * M))) := by
  let C : QStar := (𝟙 + 𝟙) * (inv (natCast q + -𝟙) * M) + (𝟙 + 𝟙) * (inv (natCast q + -𝟙) * M)
  have h : omegaRealEnergyOn V F ≤ SComplex.sumRL F (fun _ => TreeR.ofQ C) := by
    apply SComplex.sumRL_le
    intro e he
    obtain ⟨w,c,_,heq⟩ := omegaSectorEdgeCut_member TreeN.zero root q n e (hF e he)
    rw [heq]
    exact omegaRealNull_selectedEdge_square q root hq hp V hn M hM hb w c
  rw [SComplex.sumRL_ofQ,omegaRealSum_constant_count] at h
  exact h

end Rootless
end LocalStar
