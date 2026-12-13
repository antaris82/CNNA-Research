import Rootless_Global.G20SiblingKirchhoff
import LocalStar.ResponseLorentzUniqueness

open CSR CRing TField TOField ListOps FinSum

namespace LocalStar
namespace LocalGlobalBridge

open Rootless PLie

-- The concrete four-leaf child list is selected for a comparison only.
-- Its selection plays no role in the global k-sibling existence proof.

def omegaFourChildIndices : List TreeN :=
  mapL Child.idx (Child.enum four)

theorem omegaFourChildIndices_nodup : NodupL omegaFourChildIndices := by
  unfold omegaFourChildIndices
  exact nodup_mapL_inj Child.idx
    (fun _ _ h => Child.ext h) _ (Child.nodup_enum four)

theorem omegaFourChildIndices_nonempty : ∃ c, InL c omegaFourChildIndices := by
  exact ⟨q1.idx, inL_mapL Child.idx (Child.mem_enum four q1)⟩

theorem omegaFourChildIndices_count : countL omegaFourChildIndices = four := by
  rfl

theorem omegaFourChildSum (a : TreeN → QStar) :
    sumL omegaFourChildIndices a =
      sumC four (fun i : Child four => a i.idx) := by
  calc
    sumL omegaFourChildIndices a =
        sumL (Child.enum four) (fun i => a i.idx) :=
      omegaSiblingSumMap Child.idx (Child.enum four) a
    _ = sumC four (fun i : Child four => a i.idx) :=
      (sumL_eq_sumList _ _).trans (sumC_eq_fold four _).symm

theorem omegaFourSiblingMean (v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaSiblingMean v omegaFourChildIndices g =
      a3Quarter * sumC four
        (fun i : Child four => g (omegaStep TreeN.zero v i.idx)) := by
  unfold omegaSiblingMean omegaFiniteMean
  rw [omegaFourChildIndices_count, omegaFourChildSum]
  unfold a3Quarter
  rw [card_all]

theorem omegaFourSibling_balance (v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) :
    sumC four (fun i : Child four =>
      omegaSiblingMean v omegaFourChildIndices g +
        -g (omegaStep TreeN.zero v i.idx)) = 𝟘 := by
  have hh := omegaFiniteMean_balance omegaFourChildIndices
    omegaFourChildIndices_nonempty
    (fun c => g (omegaStep TreeN.zero v c))
  change sumL omegaFourChildIndices (fun c =>
    omegaSiblingMean v omegaFourChildIndices g +
      -g (omegaStep TreeN.zero v c)) = 𝟘 at hh
  rw [omegaFourChildSum] at hh
  exact hh

-- A new action identity for the *leaf block* of Pfull, not for the full
-- centre-plus-leaves operator.

theorem omegaPfull_leaf_action (f : Child four → QStar) (i : Child four) :
    sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j) =
      f i + -(a3Quarter * sumC four f) := by
  have he (j : Child four) :
      Pfull (LV.leaf i) (LV.leaf j) * f j =
        f j * delta j 𝟙 i + -(a3Quarter * f j) := by
    rw [b12h_pfull_leaf i j, right_distrib, neg_mul,
      mul_comm (delta j 𝟙 i) (f j)]
  calc
    sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j) =
        sumC four (fun j => f j * delta j 𝟙 i + -(a3Quarter * f j)) :=
      sumC_congr he
    _ = sumC four (fun j => f j * delta j 𝟙 i) +
          -(a3Quarter * sumC four f) := by
      rw [sumC_add, sumC_neg, sumC_mul_left]
    _ = f i + -(a3Quarter * sumC four f) := by
      have hdelta (j : Child four) :
          f j * delta j 𝟙 i = delta j (f j) i := by
        apply delta_cases j i (fun t => f j * t = delta j (f j) i) 𝟙
        · intro e
          rw [mul_one, delta_eq (f j) e]
        · intro ne
          rw [mul_zero, delta_ne (f j) ne]
      rw [sumC_congr hdelta, sumC_delta']

theorem omegaSquare_center_pfull (a m : QStar) :
    (m + -a) * (m + -a) =
      a * (a + -m) + m * (m + -a) := by
  have hn : a + -m = -(m + -a) := (CRing.neg_sub' a m).symm
  calc
    (m + -a) * (m + -a) =
        m * (m + -a) + (-a) * (m + -a) :=
      right_distrib _ _ _
    _ = m * (m + -a) + a * (a + -m) := by
      rw [hn, mul_neg, neg_mul]
    _ = a * (a + -m) + m * (m + -a) := add_comm _ _

theorem omegaFourSiblingEnergy_eq_PfullLeaf
    (v : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar) :
    omegaSiblingMeanEnergy v omegaFourChildIndices g =
      sumC four (fun i : Child four =>
        g (omegaStep TreeN.zero v i.idx) *
          sumC four (fun j : Child four =>
            Pfull (LV.leaf i) (LV.leaf j) *
              g (omegaStep TreeN.zero v j.idx))) := by
  let f : Child four → QStar :=
    fun i => g (omegaStep TreeN.zero v i.idx)
  let m := omegaSiblingMean v omegaFourChildIndices g
  have hbal : sumC four (fun i => m + -f i) = 𝟘 :=
    omegaFourSibling_balance v g
  have hm : m = a3Quarter * sumC four f := omegaFourSiblingMean v g
  have hf (i : Child four) :
      sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j) =
        f i + -m := by
    rw [omegaPfull_leaf_action, ← hm]
  calc
    omegaSiblingMeanEnergy v omegaFourChildIndices g =
        sumC four (fun i => (m + -f i) * (m + -f i)) := by
      unfold omegaSiblingMeanEnergy
      exact omegaFourChildSum (fun c =>
        (m + -g (omegaStep TreeN.zero v c)) *
          (m + -g (omegaStep TreeN.zero v c)))
    _ = sumC four (fun i =>
          f i * (f i + -m) + m * (m + -f i)) := by
      apply sumC_congr
      intro i
      exact omegaSquare_center_pfull (f i) m
    _ = sumC four (fun i => f i * (f i + -m)) +
          m * sumC four (fun i => m + -f i) := by
      rw [sumC_add, sumC_mul_left]
    _ = sumC four (fun i => f i * (f i + -m)) := by
      rw [hbal, mul_zero, add_zero]
    _ = sumC four (fun i =>
          f i * sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j)) := by
      apply sumC_congr
      intro i
      rw [hf i]

-- The terminal current is the negative of the centre-to-child oriented
-- primitive flux. It agrees with the action of Pfull's leaf block, not
-- automatically with the full centre-plus-leaves operator.

theorem omegaFourSibling_current_eq_PfullLeaf
    (v : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar)
    (i : Child four) :
    -omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v omegaFourChildIndices g) i.idx =
      sumC four (fun j : Child four =>
        Pfull (LV.leaf i) (LV.leaf j) *
          g (omegaStep TreeN.zero v j.idx)) := by
  have hi : InL i.idx omegaFourChildIndices :=
    inL_mapL Child.idx (Child.mem_enum four i)
  have hflux := omegaSiblingMeanPotential_flux_in v omegaFourChildIndices
    omegaFourChildIndices_nodup g i.idx hi
  let f : Child four → QStar := fun j => g (omegaStep TreeN.zero v j.idx)
  have hact := omegaPfull_leaf_action f i
  rw [← omegaFourSiblingMean v g] at hact
  calc
    -omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v omegaFourChildIndices g) i.idx =
      -(omegaSiblingMean v omegaFourChildIndices g + -f i) :=
        congrArg (fun q : QStar => -q) hflux
    _ = f i + -omegaSiblingMean v omegaFourChildIndices g :=
      CRing.neg_sub' (f i) (omegaSiblingMean v omegaFourChildIndices g)
    _ = sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j) :=
      hact.symm

theorem omegaFourSibling_globalResponse_PfullEnergy
    (v : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      OmegaFiniteFreeResponse (omegaSiblingTerminals v omegaFourChildIndices) g U
        (sumC four (fun i : Child four =>
          g (omegaStep TreeN.zero v i.idx) *
            sumC four (fun j : Child four =>
              Pfull (LV.leaf i) (LV.leaf j) *
                g (omegaStep TreeN.zero v j.idx)))) := by
  refine ⟨omegaSiblingMeanPotential v omegaFourChildIndices g, ?_⟩
  rw [← omegaFourSiblingEnergy_eq_PfullLeaf]
  exact omegaFiniteFreeResponse_finiteSiblings v omegaFourChildIndices
    omegaFourChildIndices_nodup omegaFourChildIndices_nonempty g

end LocalGlobalBridge
end LocalStar
