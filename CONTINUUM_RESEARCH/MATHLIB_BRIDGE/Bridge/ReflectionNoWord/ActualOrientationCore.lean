import Bridge.PairDefect.OmegaRealCarrier
import Phase3_0212.CL104Outlet
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.NormNum
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/ba5a86def4f54914a5204c035254922b/ActualOrientationCore.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.ActualOrientationCore.
-- No import line was renamed; all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TreeR
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.C104Orientation

open OmegaPair

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "H" => RealCore
local notation "o" => TreeN.zero

def actualCut (p : N) (a : OmegaHaarAnchorIndex) : H p →ₗ[ℝ] H p where
    toFun := P p a
    map_add' x y := omegaHaarCompletion_reminimize_add p a x y
    map_smul' t x := omegaHaarCompletion_reminimize_scale p a x (realInput t)

theorem actual_cut_idempotent (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
        actualCut p a (actualCut p a x) = actualCut p a x :=
    omegaHaarCompletion_reminimize_idem p a x

theorem actual_cut_symmetric (p : N) (a : OmegaHaarAnchorIndex) :
        (actualCut p a).IsSymmetric := by
    intro x y
    change realValue (omegaHaarCompletion_pair p (P p a x) y) =
        realValue (omegaHaarCompletion_pair p x (P p a y))
    rw [omegaHaarCompletion_reminimize_selfAdjoint]

theorem actual_cut_on_nested (p : N) (a d : OmegaHaarAnchorIndex)
        (h : OmegaHaarAnchorLE a d) (x : H p) :
        actualCut p d (actualCut p a x) = actualCut p a x :=
    omegaHaarCompletion_reminimize_nested_up p a d h x

theorem actual_cut_off_disjoint (p : N) (a d : OmegaHaarAnchorIndex)
        (h : R251EdgeDisjoint a d) (x : H p) :
        actualCut p a (actualCut p d x) = 0 :=
    omegaHaarCompletion_reminimize_disjoint_zero p a d x h

theorem actual_foil_cell_hyperplane (p v : N) (b : TreeN)
        (c d : Child (r248Arity b)) (i j : TreeN) (s t : TreeR QStar) (x : H p) :
        let w : H p := ffFoilCellMixNormal p v b c d i j s t
        ffFoilCellReflect p v b c d i j s t x = (x - (2 * inner ℝ w x) • w : H p) := by
    let w : H p := ffFoilCellMixNormal p v b c d i j s t
    change ffOutletRankReflection p omegaRealTwo w x = (x - (2 * inner ℝ w x) • w : H p)
    rw [sub_eq_add_neg]
    change omegaHaarCompletion_add p x
            (omegaHaarCompletion_neg p
                (omegaHaarCompletion_scale p (omegaRealTwo * omegaHaarCompletion_pair p w x) w)) =
        omegaHaarCompletion_add p x
            (omegaHaarCompletion_neg p
                (omegaHaarCompletion_scale p (realInput (2 * realValue
                    (omegaHaarCompletion_pair p w x))) w))
    congr 3
    apply real_injective
    rw [realInput_spec, real_mul]
    have h : realValue omegaRealTwo = 2 := by
        unfold omegaRealTwo
        rw [real_add, real_one]
        norm_num
    rw [h]

theorem actual_foil_cell_unit (p v : N) (b : TreeN)
        (c d : Child (r248Arity b)) (hc : c ≠ d) (i j : TreeN)
        (s t : TreeR QStar) (hn : s*s+t*t = 𝟙) :
        let w : H p := ffFoilCellMixNormal p v b c d i j s t
        inner ℝ w w = 1 := by
    change realValue (omegaHaarCompletion_pair p
        (ffFoilCellMixNormal p v b c d i j s t)
        (ffFoilCellMixNormal p v b c d i j s t)) = 1
    rw [ff_foil_cell_mix_normal_pair p v b c d hc, hn, real_one]

end

end CNNAComparison.C104Orientation

#print axioms CNNAComparison.C104Orientation.actualCut
#print axioms CNNAComparison.C104Orientation.actual_cut_idempotent
#print axioms CNNAComparison.C104Orientation.actual_cut_symmetric
#print axioms CNNAComparison.C104Orientation.actual_cut_on_nested
#print axioms CNNAComparison.C104Orientation.actual_cut_off_disjoint
#print axioms CNNAComparison.C104Orientation.actual_foil_cell_hyperplane
#print axioms CNNAComparison.C104Orientation.actual_foil_cell_unit
