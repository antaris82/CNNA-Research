import Phase3_0212.CL104Outlet
import Phase3_0152.PrimitiveWordEval
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/c4f65dd8ec6c4b23bd53700c4919ba74/Algebra.lean, body verbatim; integrated as native module Phase3_0212.CR19b74Algebra.

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => r181ResponseEval
local notation "B" => omegaHaarCompletion_pair

def cl104NormalLink (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (i j : TreeN) (a t : F) : R181ResponseExpr :=
  let q := OmegaHaarAnchorIndex.mk v b
  let f := ffBufferWord b c i
  let g := ffBufferWord b d j
  .sum (.scale a (p3jbFromRoot p q f.head f.tail))
       (.scale t (p3jbFromRoot p q g.head g.tail))

theorem cl104_normal_link_eval (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (i j : TreeN) (a t : F) (x : H p) :
    E p (cl104NormalLink p v b c d i j a t) x =
      p3jrDyad p (ffFoilCellMixNormal p v b c d i j a t)
        (p3jrEta p ⟨v,b⟩ (p3jrRoot b)) x := by
  unfold cl104NormalLink
  simp only [r181ResponseEval, p3jb_from_root_eval]
  apply omegaHaarCompletion_pair_ext p
  intro y
  unfold ffFoilCellMixNormal ffBufferMode p3jrDyad
  simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right]
  rw [left_distrib, mul_left_comm _ a, mul_left_comm _ t]

def cl104CellCutExpr (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (i j : TreeN) (a t : F) : R181ResponseExpr :=
  let T := cl104NormalLink p v b c d i j a t
  .sum .unit (.scale (-omegaRealTwo) (.product T (r181ResponseStar T)))

theorem cl104_cell_cut_expr_eval (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (i j : TreeN) (a t : F) (x : H p) :
    E p (cl104CellCutExpr p v b c d i j a t) x =
      ffFoilCellReflect p v b c d i j a t x := by
  let T := cl104NormalLink p v b c d i j a t
  let w := ffFoilCellMixNormal p v b c d i j a t
  let q : OmegaHaarAnchorIndex := ⟨v,b⟩
  let u := p3jrEta p q (p3jrRoot b)
  have he : ∀ z, E p T z = p3jrDyad p w u z :=
    cl104_normal_link_eval p v b c d i j a t
  have hu : B p u u = 𝟙 := p3cx_eta_at_root_unit p q
    (Child.first (TreeN.zero_lt_succ (TreeN.succ b)))
  change omegaHaarCompletion_add p x
    (omegaHaarCompletion_scale p (-omegaRealTwo)
      (E p T (E p (r181ResponseStar T) x))) = ffOutletRankReflection p omegaRealTwo w x
  rw [p3jr_star_dyad p T w u he, he]
  apply omegaHaarCompletion_pair_ext p
  intro y
  unfold p3jrDyad ffOutletRankReflection
  simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, hu, mul_one]
  rw [neg_mul, mul_assoc]

theorem cl104_lateral_in_strong_cut_scope (p : N) (g : FFLateralSite) (r : Bool) :
    ∃ T : TreeN → R181ResponseExpr, ∀ x : H p,
      OmegaHaarCompletionConverges p (fun n => E p (T n) x) (ffLateralLimit p g r x) :=
  ⟨ffWindowDirection p g r, ff_lateral_limit p g r⟩

def cl104OutletCellCutExpr (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) : R181ResponseExpr :=
  .product
    (cl104CellCutExpr p g.node g.arity k g.out TreeN.zero TreeN.zero
      (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1))
    (cl104CellCutExpr p g.node g.arity k g.out TreeN.zero TreeN.zero 𝟘 𝟙)

theorem cl104_outlet_cell_cut_expr_eval (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) (x : H p) :
    E p (cl104OutletCellCutExpr p g k b) x = ewBridgeOutletCell p g k b x := by
  unfold cl104OutletCellCutExpr ewBridgeOutletCell
  simp only [r181ResponseEval, cl104_cell_cut_expr_eval]

theorem cl104_outlet_step_in_strong_cut_scope (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) :
    ∃ T : TreeN → R181ResponseExpr, ∀ x : H p,
      OmegaHaarCompletionConverges p (fun n => E p (T n) x) (ewBridgeOutletStep p g k b x) := by
  refine ⟨fun n => .product (ffWindowDirection p g false n) (cl104OutletCellCutExpr p g k b), ?_⟩
  intro x
  change OmegaHaarCompletionConverges p
    (fun n => E p (ffWindowDirection p g false n) (E p (cl104OutletCellCutExpr p g k b) x))
    (ffLateralLimit p g false (ewBridgeOutletCell p g k b x))
  rw [cl104_outlet_cell_cut_expr_eval]
  exact ff_lateral_limit p g false (ewBridgeOutletCell p g k b x)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_normal_link_eval
#print axioms LocalStar.Rootless.cl104_cell_cut_expr_eval
#print axioms LocalStar.Rootless.cl104_lateral_in_strong_cut_scope
#print axioms LocalStar.Rootless.cl104_outlet_cell_cut_expr_eval
#print axioms LocalStar.Rootless.cl104_outlet_step_in_strong_cut_scope
