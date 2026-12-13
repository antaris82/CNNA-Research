import Rootless_Global.G483HaarRealLiftCutLimit
import Rootless_Global.G396RealExteriorAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaRealEnergyNearProbes (U : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ A : List (OmegaOrientedEdge TreeN.zero), NodupL A ∧ E ≤ omegaRealEnergyOn U A + TreeR.ofQ (eps k)

theorem omegaRealExterior_sum_filter (U : OmegaNode TreeN.zero → TreeR QStar)
    (A F : List (OmegaOrientedEdge TreeN.zero)) :
    SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) =
      omegaRealEnergyOn U (filterL (fun e => !memB e A) F) := by
  unfold omegaRealEnergyOn
  induction F with
  | nil => rfl
  | cons e F ih =>
    rw [SComplex.sumRL_cons]
    cases he : memB e A with
    | true =>
      have hn : (!memB e A) = false := by rw [he]; rfl
      rw [SComplex.filterL_cons_false F hn]
      have hh : omegaRealPrimitiveExteriorCost U A e = 𝟘 := by
        unfold omegaRealPrimitiveExteriorCost
        rw [he] <;> rfl
      rw [hh,zero_add,ih]
    | false =>
      have hn : (!memB e A) = true := by rw [he]; rfl
      rw [SComplex.filterL_cons_true F hn,SComplex.sumRL_cons]
      have hh : omegaRealPrimitiveExteriorCost U A e = omegaRealEdgeCost U e := by
        unfold omegaRealPrimitiveExteriorCost
        rw [he] <;> rfl
      rw [hh,ih]

theorem omegaRealEnergyNearProbes_tailTight (U : OmegaNode TreeN.zero → TreeR QStar) (E : TreeR QStar)
    (hE : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ E) (hn : OmegaRealEnergyNearProbes U E) :
    OmegaRealTailTight U := by
  intro k
  obtain ⟨A,hA,hnear⟩ := hn k
  refine ⟨A,hA,?_⟩
  intro F hF
  let B := filterL (fun e => !memB e A) F
  have hB : NodupL B := nodup_filterL _ hF
  have hd : ∀ e, InL e A → InL e B → False := by
    intro e ha hb
    have h := ((inL_filterL_iff (fun e => !memB e A) e F).mp hb).2
    rw [memB_true ha] at h
    cases h
  have hab := hE (appL A B) (nodup_appL_of_disj A B hA hB hd)
  have he : omegaRealEnergyOn U (appL A B) = omegaRealEnergyOn U A + omegaRealEnergyOn U B := by
    unfold omegaRealEnergyOn
    exact SComplex.sumRL_appL (omegaRealEdgeCost U) A B
  rw [he] at hab
  have h := TreeR.le_trans hab hnear
  have hc := TreeR.add_le_add_left (-omegaRealEnergyOn U A) h
  have hcanc (t : TreeR QStar) : -omegaRealEnergyOn U A + (omegaRealEnergyOn U A + t) = t := by
    rw [← add_assoc,neg_add_cancel,zero_add]
  rw [hcanc (omegaRealEnergyOn U B), hcanc (TreeR.ofQ (eps k))] at hc
  rw [omegaRealExterior_sum_filter]
  exact hc

theorem omegaRealEnergyNearProbes_of_supData (U : OmegaNode TreeN.zero → TreeR QStar)
    (D : TreeR.SupData (OmegaRealSampleEnergySet U)) : OmegaRealEnergyNearProbes U D.sup := by
  intro k
  obtain ⟨A,hA,he⟩ := D.mem (TreeN.succ (TreeN.succ k))
  refine ⟨A,hA,?_⟩
  have h := D.sup_approx k
  rw [he] at h
  exact h

theorem omegaRealEnergyNearProbes_iff_tailTight (U : OmegaNode TreeN.zero → TreeR QStar)
    (E : TreeR QStar) (hE : TreeR.IsLUB (OmegaRealSampleEnergySet U) E) :
    OmegaRealEnergyNearProbes U E ↔ OmegaRealTailTight U := by
  constructor
  · intro hn
    exact omegaRealEnergyNearProbes_tailTight U E (fun F hF => hE.1 _ ⟨F,hF,rfl⟩) hn
  · intro ht k
    obtain ⟨A,hA,hAext⟩ := ht k
    refine ⟨A,hA,hE.2 _ ?_⟩
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    have hb := omegaRealEnergyOn_le_core_add_envelope U (omegaRealEdgeCost U) A F hA hF
      (fun e => TreeR.le_refl _)
    change omegaRealEnergyOn U F ≤ omegaRealEnergyOn U A + omegaRealEnergyOn U (filterL (fun e => !memB e A) F) at hb
    have hc := hAext F hF
    rw [omegaRealExterior_sum_filter U A F] at hc
    exact TreeR.le_trans hb (TreeR.add_le_add_left (omegaRealEnergyOn U A) hc)

theorem omegaHaarRealLift_nearProbes (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    OmegaRealEnergyNearProbes (omegaHaarRealLift b root hq hp z label hl x)
      (omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) := by
  intro k
  obtain ⟨N,hN⟩ := omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x k
  exact ⟨omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N,
    omegaSectorEdgeCut_nodup _ _ _ _,(hN N (TreeN.le_refl N)).2⟩

theorem omegaHaarRealLift_tailTight (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    OmegaRealTailTight (omegaHaarRealLift b root hq hp z label hl x) := by
  apply omegaRealEnergyNearProbes_tailTight _ _ _ (omegaHaarRealLift_nearProbes b root hq hp z label hl x)
  intro F hF
  exact (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩

end Rootless
end LocalStar
