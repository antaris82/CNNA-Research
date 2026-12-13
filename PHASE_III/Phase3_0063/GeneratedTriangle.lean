import Phase3_0062.LineHolonomyWitness
import Phase3_0011.GlobalMatrixUnits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "M" => p3kGlobalMatrixExpr o b x ρ
local notation "n0" => TreeN.zero
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ n2)
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "B₃" => p3blBargmann o b x ρ

def p3bmTriangleExpr (j : TreeN) (a : TreeR QStar) : R181ResponseExpr :=
  .scale a (.sum (M n0 n0) (M j n0))

theorem p3bm_triangle_expr_eval (j : TreeN) (a : TreeR QStar) :
    r181ResponseEval o (p3bmTriangleExpr o b x ρ j a) (R (u n0)) = R (Aₛ a (A₊ (u n0) (u j))) := by
  change omegaHaarCompletion_scale o a (omegaHaarCompletion_add o
    (r181ResponseEval o (M n0 n0) (R (u n0))) (r181ResponseEval o (M j n0) (R (u n0)))) = _
  rw [p3k_global_matrix_realized,p3k_global_matrix_realized,p3k_matrix_unit_on_unit,p3k_matrix_unit_on_unit,
    p3h_pair_realize_scale,p3h_pair_realize_add]

theorem p3bm_response_triangle (a : TreeR QStar) :
    ∃ B F : V,
      r181ResponseEval o (p3bmTriangleExpr o b x ρ n2 a) (R (u n0)) = R B ∧
      r181ResponseEval o (p3bmTriangleExpr o b x ρ n3 a) (R (u n0)) = R F ∧
      B₃ (u n0) B F = (a*((a*a)*a),a*((a*a)*a)) := by
  exact ⟨Aₛ a (A₊ (u n0) (u n2)),Aₛ a (A₊ (u n0) (u n3)),
    p3bm_triangle_expr_eval o b x ρ n2 a,p3bm_triangle_expr_eval o b x ρ n3 a,p3bl_frame_triangle o b x ρ a⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bmTriangleExpr
#print axioms LocalStar.Rootless.p3bm_triangle_expr_eval
#print axioms LocalStar.Rootless.p3bm_response_triangle
