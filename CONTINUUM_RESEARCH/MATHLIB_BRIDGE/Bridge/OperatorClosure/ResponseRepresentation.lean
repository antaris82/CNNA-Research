import Bridge.OperatorClosure.NativeEdgeGap
import Bridge.PairDefect.OmegaRealCarrier
import Rootless_Global.G692HaarResponseAlgebraLinear
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
-- CL-19 (claim 9725807db8e846a5911af0ba1c602a6e): accepted candidate ResponseRepresentation.lean, body verbatim; integrated as comparison module Bridge.OperatorClosure.ResponseRepresentation.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; the CL-86 module OmegaRealCarrier to its integrated path Bridge.PairDefect.OmegaRealCarrier; all other lines are unchanged.

open scoped InnerProductSpace CNNAComparison.OmegaPair

namespace CNNAComparison.CL19

open LocalStar LocalStar.Rootless LocalStar.Rootless.CL19 CNNAComparison.OmegaPair

noncomputable section

abbrev Hilbert (p : Node) := RealHilbert p
abbrev Op (p : Node) := Hilbert p →L[ℝ] Hilbert p

local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair

private def inclusion (p : Node) : RealCore p →ₗ[ℝ] Hilbert p :=
    UniformSpace.Completion.toComplₗᵢ.toLinearMap

private def sectorCore (p : Node) (a : OmegaHaarAnchorIndex) : RealCore p →ₗ[ℝ] RealCore p where
    toFun := P p a
    map_add' := omegaHaarCompletion_reminimize_add p a
    map_smul' r u := omegaHaarCompletion_reminimize_scale p a u (realInput r)

private theorem sectorNorm (p : Node) (a : OmegaHaarAnchorIndex) (u : RealCore p) :
    ‖(inclusion p).comp (sectorCore p a) u‖ ≤ 1 * ‖inclusion p u‖ := by
    rw [one_mul]
    change ‖embed p (P p a u)‖ ≤ ‖embed p u‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,embed_pair,embed_pair,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact (real_le _ _).1 (omegaHaarCompletion_reminimize_energy_le p a u)

def sector (p : Node) (a : OmegaHaarAnchorIndex) : Op p :=
    ((inclusion p).comp (sectorCore p a)).extendOfNorm (inclusion p)

theorem sector_embed (p : Node) (a : OmegaHaarAnchorIndex) (u : Vec p) :
    sector p a (embed p u) = embed p (P p a u) :=
    LinearMap.extendOfNorm_eq (embed_dense p) ⟨1,sectorNorm p a⟩ u

private def expr (p : Node) : R181ResponseExpr → Op p
    | .unit => 1
    | .sector a => sector p a
    | .sum X Y => expr p X + expr p Y
    | .scale r X => realValue r • expr p X
    | .product X Y => expr p X * expr p Y

theorem embed_add (p : Node) (u v : Vec p) :
    embed p (omegaHaarCompletion_add p u v) = embed p u + embed p v :=
    (inclusion p).map_add u v

theorem embed_scale (p : Node) (r : TreeR QStar) (u : Vec p) :
    embed p (omegaHaarCompletion_scale p r u) = realValue r • embed p u := by
    have hh : realInput (realValue r) = r := real_injective (realInput_spec _)
    have h := (inclusion p).map_smul (realValue r) (show RealCore p from u)
    change embed p (omegaHaarCompletion_scale p (realInput (realValue r)) u) = _ at h
    rw [hh] at h
    exact h

private theorem expr_embed (p : Node) (X : R181ResponseExpr) (u : Vec p) :
    expr p X (embed p u) = embed p (r181ResponseEval p X u) := by
    induction X generalizing u with
    | unit => rfl
    | sector a => exact sector_embed p a u
    | sum X Y hx hy =>
        change expr p X (embed p u) + expr p Y (embed p u) =
            embed p (omegaHaarCompletion_add p (r181ResponseEval p X u) (r181ResponseEval p Y u))
        rw [hx,hy,embed_add]
    | scale r X hx =>
        change realValue r • expr p X (embed p u) =
            embed p (omegaHaarCompletion_scale p r (r181ResponseEval p X u))
        rw [hx,embed_scale]
    | product X Y hx hy =>
        change expr p X (expr p Y (embed p u)) = embed p (r181ResponseEval p X (r181ResponseEval p Y u))
        rw [hy,hx]

def represent (p : Node) : R181ResponseAlgebra p → Op p :=
    Quot.lift (expr p) (fun X Y h => by
        ext u
        refine UniformSpace.Completion.induction_on u
            (isClosed_eq (expr p X).continuous (expr p Y).continuous) ?_
        intro v
        change expr p X (embed p v) = expr p Y (embed p v)
        rw [expr_embed,expr_embed]
        exact congrArg (embed p) (congrFun h v))

theorem represent_embed (p : Node) (A : R181ResponseAlgebra p) (u : Vec p) :
    represent p A (embed p u) = embed p (r181AlgebraRep p A u) := by
    induction A using Quot.inductionOn with
    | _ X => exact expr_embed p X u

theorem represent_injective (p : Node) : Function.Injective (represent p) := by
    intro A C he
    apply r181AlgebraRep_injective p
    funext u
    apply embed_injective p
    rw [← represent_embed,← represent_embed,he]

theorem represent_one (p : Node) : represent p (r181AlgebraOne p) = 1 := rfl

theorem represent_sector (p : Node) (a : OmegaHaarAnchorIndex) :
    represent p (r181AlgebraClass p (.sector a)) = sector p a := rfl

theorem represent_mul (p : Node) (A C : R181ResponseAlgebra p) :
    represent p (r181AlgebraMul p A C) = represent p A * represent p C := by
    induction A using Quot.inductionOn with
    | _ X => induction C using Quot.inductionOn with
      | _ Y => rfl

theorem represent_add (p : Node) (A C : R181ResponseAlgebra p) :
    represent p (r181AlgebraAdd p A C) = represent p A + represent p C := by
    induction A using Quot.inductionOn with
    | _ X => induction C using Quot.inductionOn with
      | _ Y => rfl

theorem represent_scale (p : Node) (r : ℝ) (A : R181ResponseAlgebra p) :
    represent p (r181AlgebraScale p (realInput r) A) = r • represent p A := by
    induction A using Quot.inductionOn with
    | _ X =>
        change realValue (realInput r) • expr p X = r • expr p X
        rw [realInput_spec]

theorem represent_adjoint (p : Node) (A : R181ResponseAlgebra p) :
    represent p (r181AlgebraStar p A) = (represent p A).adjoint := by
    ext z
    apply ext_inner_left ℝ
    intro w
    refine UniformSpace.Completion.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro z'
    refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro w'
    change ⟪embed p w',represent p (r181AlgebraStar p A) (embed p z')⟫_ℝ =
        ⟪embed p w',(represent p A).adjoint (embed p z')⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right,represent_embed,represent_embed,embed_pair,embed_pair,
        r181AlgebraStar_adjoint]

end
end CNNAComparison.CL19

#print axioms CNNAComparison.CL19.sector_embed
#print axioms CNNAComparison.CL19.embed_add
#print axioms CNNAComparison.CL19.embed_scale
#print axioms CNNAComparison.CL19.represent_embed
#print axioms CNNAComparison.CL19.represent_injective
#print axioms CNNAComparison.CL19.represent_one
#print axioms CNNAComparison.CL19.represent_sector
#print axioms CNNAComparison.CL19.represent_mul
#print axioms CNNAComparison.CL19.represent_add
#print axioms CNNAComparison.CL19.represent_scale
#print axioms CNNAComparison.CL19.represent_adjoint
