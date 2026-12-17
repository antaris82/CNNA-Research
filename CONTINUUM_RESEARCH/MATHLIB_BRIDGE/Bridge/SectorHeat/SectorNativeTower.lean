import Bridge.SectorHeat.SectorNative
import Bridge.SectorHeat.SectorHeat
import Rootless_Global.G398LevelHaarForm
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorNativeTower.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorNativeTower.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField
open CNNAComparison
open scoped BigOperators

namespace CL36Sector

noncomputable section

theorem nativeCylinderL2_add (q n : TreeN) [NeZero (IndexPort.count q)]
    (f g : OmegaCylinderLevelData q n) :
    nativeCylinderL2 q n (fun w => f w + g w) = nativeCylinderL2 q n f + nativeCylinderL2 q n g := by
    change cylinderLinear (IndexPort.count q) (IndexPort.count n)
        (fun a => rationalValue (f (nativeCell q n a) + g (nativeCell q n a))) = _
    simp only [rational_add]
    exact map_add (cylinderLinear (IndexPort.count q) (IndexPort.count n))
        (fun a => rationalValue (f (nativeCell q n a))) (fun a => rationalValue (g (nativeCell q n a)))

def nativeCellCode (q n : TreeN) (a : Prefix (IndexPort.count q) (IndexPort.count n)) :
    OmegaCylinderLevelData q n := by
    classical
    exact fun w => if w = nativeCell q n a then 𝟙 else 𝟘

theorem native_cellIndicator (q n : TreeN) [NeZero (IndexPort.count q)]
    (a : Prefix (IndexPort.count q) (IndexPort.count n)) :
    nativeCylinderL2 q n (nativeCellCode q n a) = cellIndicator (IndexPort.count q) a := by
    unfold nativeCylinderL2 cellIndicator
    congr 1
    funext b
    unfold nativeCellCode
    by_cases h : b = a
    · subst b
      rw [ite_eq_left rfl,rational_one,ite_eq_left rfl]
    · have hne : nativeCell q n b ≠ nativeCell q n a := fun e => h ((nativeWord_bijective q n).1 e)
      rw [ite_eq_right hne,ite_eq_right h,rational_zero]

theorem native_detail_average_zero (q n : TreeN) [NeZero (IndexPort.count q)]
    (hq : (𝟘 : QStar) < natCast q) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    cylinderAverage (IndexPort.count q) (IndexPort.count n)
      (nativeCylinderL2 q (TreeN.succ n) (omegaCylinderLevelDetail q n f)) = 0 := by
    rw [cylinderAverage_formula]
    have h (a : Prefix (IndexPort.count q) (IndexPort.count n)) :
        cellMeanTable (IndexPort.count q) (IndexPort.count n)
          (nativeCylinderL2 q (TreeN.succ n) (omegaCylinderLevelDetail q n f)) a = 0 := by
        unfold cellMeanTable
        rw [← cellIndicator_integral,← native_cellIndicator,
            ← nativeCylinderL2_refine q n (nativeCellCode q n a),
            nativeCylinderL2_exact_pair q (TreeN.succ n) hq,
            omegaCylinderLevelDetail_orthogonal q n hq,rational_zero,MulZeroClass.mul_zero]
    have he := funext h
    rw [he]
    exact map_zero (cylinderLinear (IndexPort.count q) (IndexPort.count n))

theorem native_average_is_mean (q n : TreeN) [NeZero (IndexPort.count q)]
    (hq : (𝟘 : QStar) < natCast q) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    cylinderAverage (IndexPort.count q) (IndexPort.count n) (nativeCylinderL2 q (TreeN.succ n) f) =
      nativeCylinderL2 q n (omegaCylinderLevelMean q n f) := by
    nth_rw 1 [← omegaCylinderLevelHaar_reconstruct q n f]
    rw [nativeCylinderL2_add,map_add,native_detail_average_zero q n hq,_root_.add_zero,
        nativeCylinderL2_refine q n]
    exact cylinderAverage_fixes _ ⟨_,rfl⟩

theorem native_projectionDetail (q n : TreeN) [NeZero (IndexPort.count q)]
    (hq : (𝟘 : QStar) < natCast q) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    cylinderDetail (IndexPort.count q) (IndexPort.count n) (nativeCylinderL2 q (TreeN.succ n) f) =
      nativeCylinderL2 q (TreeN.succ n) (omegaCylinderLevelDetail q n f) := by
    change cylinderAverage _ (IndexPort.count n + 1) (nativeCylinderL2 q (TreeN.succ n) f) -
      cylinderAverage _ (IndexPort.count n) (nativeCylinderL2 q (TreeN.succ n) f) = _
    rw [cylinderAverage_fixes _ (show nativeCylinderL2 q (TreeN.succ n) f ∈
          cylinderSpace (IndexPort.count q) (IndexPort.count n + 1) from ⟨_,rfl⟩),
        native_average_is_mean q n hq,sub_eq_iff_eq_add]
    rw [← nativeCylinderL2_refine q n (omegaCylinderLevelMean q n f),_root_.add_comm,
        ← nativeCylinderL2_add,omegaCylinderLevelHaar_reconstruct]


theorem native_detail_energy_actual (q n : TreeN) [NeZero (IndexPort.count q)]
    (hq : (𝟘 : QStar) < natCast q) (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    rationalValue (omegaHaarFiniteEnergyPair
      (omegaCylinderLevelPot q (TreeN.succ n) (omegaCylinderLevelDetail q n f))
      (omegaCylinderLevelPot q (TreeN.succ n) (omegaCylinderLevelDetail q n g))) =
    boundaryRate (IndexPort.count q : ℝ) (IndexPort.count n) *
        inner ℝ
          (cylinderDetail (IndexPort.count q) (IndexPort.count n) (nativeCylinderL2 q (TreeN.succ n) f))
          (cylinderDetail (IndexPort.count q) (IndexPort.count n) (nativeCylinderL2 q (TreeN.succ n) g)) := by
    rw [CNNAComparison.boundary_native_detail_energy,count_eq_port q,count_eq_port n,
        native_projectionDetail q n hq,native_projectionDetail q n hq,
        nativeCylinderL2_exact_pair q (TreeN.succ n) hq]

end
end CL36Sector
