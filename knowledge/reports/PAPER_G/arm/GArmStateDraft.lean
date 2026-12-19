import GFiniteResponseDraft
import EscapeCharacterDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffLateralOut
local notation "S" => omegaHaarCompletion_scale
local notation "W" => ffO6LadderWeight
local notation "R" => r181AlgebraRep
local notation "I" => r181AlgebraOne
local notation "M" => r181AlgebraMul
local notation "V" => r185VectorState

def armSector (p : N) (g : FFLateralSite) : R181ResponseAlgebra p :=
    r181AlgebraClass p (.sector (ffBufferRead g.node g.arity g.out))

theorem arm_sector_fixes (p : N) (g : FFLateralSite) (x : Arm p g) :
    R p (armSector p g) (read x) = read x := by
    obtain ⟨k,h⟩ := arm_support x
    have aux (y : H p) (hy : FFO6WindowCore p g k y) :
        omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity g.out) y = y := by
        induction hy with
        | zero => exact omegaHaarCompletion_reminimize_zero _ _
        | mode j _ => exact ff_buffer_read_same p g.node g.arity g.out j
        | scale c hy ih => rw [omegaHaarCompletion_reminimize_scale, ih]
        | add hy hz iy iz => rw [omegaHaarCompletion_reminimize_add, iy, iz]
    exact aux _ h

theorem escape_not_arm_extensional (p : N) (g : FFLateralSite) :
    ∃ a b : R181ResponseAlgebra p,
        (∀ x : Arm p g, R p a (read x) = R p b (read x)) ∧
        gEscape p a = 𝟘 ∧ gEscape p b = 𝟙 := by
    exact ⟨armSector p g,I p,fun x => (arm_sector_fixes p g x).trans
        (r181AlgebraOne_rep p _).symm,g_escape_sector p _,g_escape_one p⟩

def finiteBracket (p : N) (g : FFLateralSite) (r : F) (k : TreeN) : R181ResponseAlgebra p :=
    let L := r181AlgebraClass p (windowExpr p g (W r) true k)
    let U := r181AlgebraClass p (windowExpr p g (W r) false k)
    r181AlgebraAdd p (M p L U) (r181AlgebraScale p (-𝟙) (M p U L))

theorem finite_bracket_rep (p : N) (g : FFLateralSite) (r : F) (k : TreeN) (x : H p) :
    R p (finiteBracket p g r k) x = ffO6WeightedWindowBracket p g (W r) k x := by
    unfold finiteBracket
    dsimp only
    rw [r181AlgebraAdd_rep, r181AlgebraScale_rep, r184Scale_minusOne,
        r181AlgebraMul_rep, r181AlgebraMul_rep]
    change omegaHaarCompletion_difference p (r181ResponseEval p (windowExpr p g (W r) true k)
        (r181ResponseEval p (windowExpr p g (W r) false k) x))
        (r181ResponseEval p (windowExpr p g (W r) false k)
        (r181ResponseEval p (windowExpr p g (W r) true k) x)) = _
    rw [window_realized, window_realized, window_realized, window_realized]
    rfl

theorem finite_bracket_escape (p : N) (g : FFLateralSite) (r : F) (k : TreeN) :
    gEscape p (finiteBracket p g r k) = 𝟘 := by
    unfold finiteBracket
    dsimp only
    rw [g_escape_add, g_escape_scale, g_escape_mul, g_escape_mul, neg_mul, one_mul,
        mul_comm (gEscape p (r181AlgebraClass p (windowExpr p g (W r) true k))), add_neg_cancel]

theorem finite_bracket_arm (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (x : Arm p g) :
    ∃ n, ∀ k, TreeN.PathLE n k →
        R p (finiteBracket p g r k) (read x) = S p r (read x) := by
    obtain ⟨n,h⟩ := arm_support x
    refine ⟨n,fun k hk => ?_⟩
    rw [finite_bracket_rep, ff_o6_window_bracket_stabilizes p g r hr n k hk _ h]

theorem mode_window_order (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) :
    let f := fun j k => V p (X p g j) (finiteBracket p g r k)
    (∀ j k, TreeN.PathLT j k → f j k = r) ∧
    (∀ k j, TreeN.PathLT k j → f j k = 𝟘) ∧
    (∀ j, f (TreeN.succ j) (TreeN.succ j) = -(ffO6LadderCount (TreeN.succ j)*r)) := by
    dsimp only
    unfold r185VectorState
    refine ⟨fun j k h => ?_, fun k j h => ?_, fun j => ?_⟩
    · rw [finite_bracket_rep, ff_o6_window_bracket_interior p g r hr k j h,
          omegaHaarCompletion_pair_scale_right, ff_o6_lateral_unit, mul_one]
    · rw [finite_bracket_rep, ff_o6_window_bracket_exterior p g (W r) k j h,
          omegaHaarCompletion_pair_zero_right]
    · rw [finite_bracket_rep, ff_o6_window_bracket_edge p g r hr j,
          omegaHaarCompletion_pair_scale_right, ff_o6_lateral_unit, mul_one]

end LocalStar.Rootless.PaperG
