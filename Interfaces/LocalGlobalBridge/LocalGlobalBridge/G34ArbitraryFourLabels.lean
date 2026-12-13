import LocalGlobalBridge.G33PfullSiblingEnergy
import Rootless_Global.G18SiblingUniqueness

open CSR CRing TField TOField ListOps FinSum

namespace LocalStar
namespace LocalGlobalBridge

open Rootless PLie

-- The four child labels are a freely chosen injection into the primitive
-- infinite alphabet. Neither the global tree nor its free response selects
-- the labels 0--3. The finite cardinality four enters only in the Pfull bridge.

def omegaFourChosenIndices (ι : Child four → TreeN) : List TreeN :=
  mapL ι (Child.enum four)

theorem omegaFourChosenIndices_nodup (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j) :
    NodupL (omegaFourChosenIndices ι) := by
  unfold omegaFourChosenIndices
  exact nodup_mapL_inj ι hinj _ (Child.nodup_enum four)

theorem omegaFourChosenIndices_nonempty (ι : Child four → TreeN) :
    ∃ c, InL c (omegaFourChosenIndices ι) := by
  exact ⟨ι q1, inL_mapL ι (Child.mem_enum four q1)⟩

theorem omegaFourChosenIndices_count (ι : Child four → TreeN) :
    countL (omegaFourChosenIndices ι) = four := by
  rfl

theorem omegaFourChosenSum (ι : Child four → TreeN)
    (a : TreeN → QStar) :
    sumL (omegaFourChosenIndices ι) a =
      sumC four (fun i : Child four => a (ι i)) := by
  calc
    sumL (omegaFourChosenIndices ι) a =
        sumL (Child.enum four) (fun i => a (ι i)) :=
      omegaSiblingSumMap ι (Child.enum four) a
    _ = sumC four (fun i : Child four => a (ι i)) :=
      (sumL_eq_sumList _ _).trans (sumC_eq_fold four _).symm

theorem omegaFourChosenMean (v : OmegaNode TreeN.zero)
    (ι : Child four → TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaSiblingMean v (omegaFourChosenIndices ι) g =
      a3Quarter * sumC four
        (fun i : Child four => g (omegaStep TreeN.zero v (ι i))) := by
  unfold omegaSiblingMean omegaFiniteMean
  rw [omegaFourChosenIndices_count, omegaFourChosenSum]
  unfold a3Quarter
  rw [card_all]

theorem omegaFourChosen_balance (v : OmegaNode TreeN.zero)
    (ι : Child four → TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    sumC four (fun i : Child four =>
      omegaSiblingMean v (omegaFourChosenIndices ι) g +
        -g (omegaStep TreeN.zero v (ι i))) = 𝟘 := by
  have hh := omegaFiniteMean_balance (omegaFourChosenIndices ι)
    (omegaFourChosenIndices_nonempty ι)
    (fun c => g (omegaStep TreeN.zero v c))
  change sumL (omegaFourChosenIndices ι) (fun c =>
    omegaSiblingMean v (omegaFourChosenIndices ι) g +
      -g (omegaStep TreeN.zero v c)) = 𝟘 at hh
  rw [omegaFourChosenSum] at hh
  exact hh

-- These identities are conditional only on the four labels being distinct.
-- They compare the already independently built Omega minimizer with the leaf
-- block of Pfull. They do not identify complete response operators.

theorem omegaFourChosenEnergy_eq_PfullLeaf
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaSiblingMeanEnergy v (omegaFourChosenIndices ι) g =
      sumC four (fun i : Child four =>
        g (omegaStep TreeN.zero v (ι i)) *
          sumC four (fun j : Child four =>
            Pfull (LV.leaf i) (LV.leaf j) *
              g (omegaStep TreeN.zero v (ι j)))) := by
  let f : Child four → QStar :=
    fun i => g (omegaStep TreeN.zero v (ι i))
  let m := omegaSiblingMean v (omegaFourChosenIndices ι) g
  have hbal : sumC four (fun i => m + -f i) = 𝟘 :=
    omegaFourChosen_balance v ι g
  have hm : m = a3Quarter * sumC four f := omegaFourChosenMean v ι g
  have hf (i : Child four) :
      sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j) =
        f i + -m := by
    rw [omegaPfull_leaf_action, ← hm]
  calc
    omegaSiblingMeanEnergy v (omegaFourChosenIndices ι) g =
        sumC four (fun i => (m + -f i) * (m + -f i)) := by
      unfold omegaSiblingMeanEnergy
      exact omegaFourChosenSum ι (fun c =>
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

theorem omegaFourChosen_current_eq_PfullLeaf
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j)
    (g : OmegaNode TreeN.zero → QStar) (i : Child four) :
    -omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v (omegaFourChosenIndices ι) g) (ι i) =
      sumC four (fun j : Child four =>
        Pfull (LV.leaf i) (LV.leaf j) *
          g (omegaStep TreeN.zero v (ι j))) := by
  have hi : InL (ι i) (omegaFourChosenIndices ι) :=
    inL_mapL ι (Child.mem_enum four i)
  have hflux := omegaSiblingMeanPotential_flux_in v (omegaFourChosenIndices ι)
    (omegaFourChosenIndices_nodup ι hinj) g (ι i) hi
  let f : Child four → QStar := fun j => g (omegaStep TreeN.zero v (ι j))
  have hact := omegaPfull_leaf_action f i
  rw [← omegaFourChosenMean v ι g] at hact
  calc
    -omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v (omegaFourChosenIndices ι) g) (ι i) =
      -(omegaSiblingMean v (omegaFourChosenIndices ι) g + -f i) :=
        congrArg (fun q : QStar => -q) hflux
    _ = f i + -omegaSiblingMean v (omegaFourChosenIndices ι) g :=
      CRing.neg_sub' (f i) (omegaSiblingMean v (omegaFourChosenIndices ι) g)
    _ = sumC four (fun j => Pfull (LV.leaf i) (LV.leaf j) * f j) :=
      hact.symm

theorem omegaFourChosen_globalResponse_PfullEnergy
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      OmegaFiniteFreeResponse (omegaSiblingTerminals v (omegaFourChosenIndices ι)) g U
        (sumC four (fun i : Child four =>
          g (omegaStep TreeN.zero v (ι i)) *
            sumC four (fun j : Child four =>
              Pfull (LV.leaf i) (LV.leaf j) *
                g (omegaStep TreeN.zero v (ι j))))) := by
  refine ⟨omegaSiblingMeanPotential v (omegaFourChosenIndices ι) g, ?_⟩
  rw [← omegaFourChosenEnergy_eq_PfullLeaf]
  exact omegaFiniteFreeResponse_finiteSiblings v (omegaFourChosenIndices ι)
    (omegaFourChosenIndices_nodup ι hinj) (omegaFourChosenIndices_nonempty ι) g

theorem omegaFourChosen_globalResponse_unique
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      (omegaSiblingTerminals v (omegaFourChosenIndices ι)) g U E) :
    U = omegaSiblingMeanPotential v (omegaFourChosenIndices ι) g ∧
      E = omegaSiblingMeanEnergy v (omegaFourChosenIndices ι) g := by
  exact omegaFiniteFreeResponse_finiteSiblings_unique v (omegaFourChosenIndices ι)
    (omegaFourChosenIndices_nodup ι hinj) (omegaFourChosenIndices_nonempty ι)
    g U E hU

end LocalGlobalBridge
end LocalStar
