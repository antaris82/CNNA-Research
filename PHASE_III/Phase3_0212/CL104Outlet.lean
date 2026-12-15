import Phase3_0212.CL104TwoTick
import Phase3_0191.GenesisFoilCellMixing
import Phase3_0174.GenesisPairedLateralEntry
-- CL-104 (claim 2eb3307c1aff44d09e56ac830512d75d): accepted candidate CL104Outlet.lean, body verbatim except the intra-candidate import CL104TwoTick renamed to Phase3_0212.CL104TwoTick; integrated as native module Phase3_0212.CL104Outlet.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "o" => TreeN.zero
local notation "two" => omegaRealTwo

set_option maxHeartbeats 4000000

/-- The bank mode `u` of the third child `k`, age zero. -/
def cl104U (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) : H p :=
  ffBufferMode p g.node g.arity (ffBufferWord g.arity k o)

theorem cl104_cell_pair_right (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (a b : F) (x z : H p) :
    B p z (ffFoilCellReflect p g.node g.arity k g.out o o a b x) =
      B p z x + -((two * (a * B p (cl104U p g k) x + b * B p (ffLateralOut p g o) x)) *
        (a * B p z (cl104U p g k) + b * B p z (ffLateralOut p g o))) := by
  unfold ffFoilCellReflect ffOutletRankReflection ffFoilCellMixNormal
  simp only [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_add_right]
  rfl

/-- The bridge-outlet cell of the ChatGPT draft (2026-12-15 BRIDGE-OUTLET), taken over verbatim. -/
def ewBridgeOutletCell (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) (x : H p) : H p :=
  ffFoilCellReflect p g.node g.arity k g.out o o
    (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1)
    (ffFoilCellReflect p g.node g.arity k g.out o o 𝟘 𝟙 x)

/-- One outlet step `F = L ∘ R` (draft definition, verbatim). -/
def ewBridgeOutletStep (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) (x : H p) : H p :=
  ffLateralLimit p g false (ewBridgeOutletCell p g k b x)

/-- The global inverse candidate `F⁻¹ = H₀ H₁ L_true`. -/
def ewBridgeOutletInv (p : N) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (b : TreeN) (x : H p) : H p :=
  ffFoilCellReflect p g.node g.arity k g.out o o 𝟘 𝟙
    (ffFoilCellReflect p g.node g.arity k g.out o o
      (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1) (ffLateralLimit p g true x))

/-! ## Scalar identities (certified by `polyCheck`, residual on the unit circle) -/

local notation "x0" => PE.var TreeN.zero
local notation "x1" => PE.var (TreeN.succ TreeN.zero)
local notation "x2" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "x3" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "x4" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
local notation "x5" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))

theorem cl104_alg_rot_u (c s X Y : F) (hu : c*c+s*s = 𝟙) :
    X + -((𝟙+𝟙)*s*(s*X + -c*Y)) = (c*c + -(s*s))*X + (s*c+c*s)*Y := by
  have hc : polyCheck (x2 + -((PE.one+PE.one)*x1*(x1*x2 + -x0*x3)))
      (((x0*x0 + -(x1*x1))*x2 + (x1*x0+x0*x1)*x3) + (PE.one + -(x0*x0+x1*x1))*x2) = true := by
    decide +kernel
  have h := polyCheck_sound (ρ := lookup [c, s, X, Y]) hc
  refine h.trans ?_
  change ((c*c + -(s*s))*X + (s*c+c*s)*Y) + (𝟙 + -(c*c+s*s))*X = _
  rw [hu, add_neg_cancel, zero_mul, add_zero]

theorem cl104_alg_rot_v (c s X Y : F) (hu : c*c+s*s = 𝟙) :
    Y + -((𝟙+𝟙)*Y) + -((𝟙+𝟙)*(-c*(𝟙 + -(𝟙+𝟙)))*(s*X + -c*Y)) =
      -(s*c+c*s)*X + (c*c + -(s*s))*Y := by
  have hc : polyCheck (x3 + -((PE.one+PE.one)*x3) +
        -((PE.one+PE.one)*(-x0*(PE.one + -(PE.one+PE.one)))*(x1*x2 + -x0*x3)))
      ((-(x1*x0+x0*x1)*x2 + (x0*x0 + -(x1*x1))*x3) + (PE.one + -(x0*x0+x1*x1))*(-x3)) = true := by
    decide +kernel
  have h := polyCheck_sound (ρ := lookup [c, s, X, Y]) hc
  refine h.trans ?_
  change (-(s*c+c*s)*X + (c*c + -(s*s))*Y) + (𝟙 + -(c*c+s*s))*(-Y) = _
  rw [hu, add_neg_cancel, zero_mul, add_zero]

section Site
variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
  (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx)

include hko in
theorem cl104_k_ne_out : k ≠ g.out := fun h => hko (congrArg Child.idx h)

include hki in
theorem cl104_k_ne_in : k ≠ g.inlet := fun h => hki (congrArg Child.idx h)

theorem cl104_out_ne_in : g.out ≠ g.inlet := fun h => g.separate (congrArg Child.idx h)

theorem cl104_gUU : B p (cl104U p g k) (cl104U p g k) = 𝟙 :=
  (ff_buffer_arm_gram p g.node g.arity k).1 o

theorem cl104_gVV (j : TreeN) : B p (ffLateralOut p g j) (ffLateralOut p g j) = 𝟙 :=
  (ff_buffer_arm_gram p g.node g.arity g.out).1 j

theorem cl104_gVVne (i j : TreeN) (h : i ≠ j) : B p (ffLateralOut p g i) (ffLateralOut p g j) = 𝟘 :=
  (ff_buffer_arm_gram p g.node g.arity g.out).2 i j h

theorem cl104_gWW (j : TreeN) : B p (ffLateralIn p g j) (ffLateralIn p g j) = 𝟙 :=
  (ff_buffer_arm_gram p g.node g.arity g.inlet).1 j

theorem cl104_gWWne (i j : TreeN) (h : i ≠ j) : B p (ffLateralIn p g i) (ffLateralIn p g j) = 𝟘 :=
  (ff_buffer_arm_gram p g.node g.arity g.inlet).2 i j h

include hko in
theorem cl104_gUV (j : TreeN) : B p (cl104U p g k) (ffLateralOut p g j) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.node g.arity k g.out (cl104_k_ne_out g k hko) o j

include hko in
theorem cl104_gVU (j : TreeN) : B p (ffLateralOut p g j) (cl104U p g k) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm]; exact cl104_gUV p g k hko j

include hki in
theorem cl104_gUW (j : TreeN) : B p (cl104U p g k) (ffLateralIn p g j) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.node g.arity k g.inlet (cl104_k_ne_in g k hki) o j

include hki in
theorem cl104_gWU (j : TreeN) : B p (ffLateralIn p g j) (cl104U p g k) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm]; exact cl104_gUW p g k hki j

theorem cl104_gVW (i j : TreeN) : B p (ffLateralOut p g i) (ffLateralIn p g j) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet (cl104_out_ne_in g) i j

theorem cl104_gWV (i j : TreeN) : B p (ffLateralIn p g i) (ffLateralOut p g j) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm]; exact cl104_gVW p g j i

include hko in
/-- The cell rotation `R = H₁ H₀` on `u`: the native two-tick coefficients appear. -/
theorem cl104_rot_u (b : TreeN) :
    ewBridgeOutletCell p g k b (cl104U p g k) =
      A p (S p (cl104A b) (cl104U p g k)) (S p (cl104Beta b) (ffLateralOut p g o)) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold ewBridgeOutletCell
  simp only [cl104_cell_pair_right, cl104_gUU, cl104_gUV p g k hko, cl104_gVU p g k hko, cl104_gVV,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero]
  unfold cl104A cl104Beta cl104C cl104S omegaRealTwo
  exact cl104_alg_rot_u _ _ _ _ (cl104_unit b)

include hko in
/-- The cell rotation on the age-zero outlet slot `v₀`. -/
theorem cl104_rot_v (b : TreeN) :
    ewBridgeOutletCell p g k b (ffLateralOut p g o) =
      A p (S p (-cl104Beta b) (cl104U p g k)) (S p (cl104A b) (ffLateralOut p g o)) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold ewBridgeOutletCell
  simp only [cl104_cell_pair_right, cl104_gUU, cl104_gUV p g k hko, cl104_gVU p g k hko, cl104_gVV,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero]
  unfold cl104A cl104Beta cl104C cl104S omegaRealTwo
  exact cl104_alg_rot_v _ _ _ _ (cl104_unit b)

/-- Spectator law: the cell rotation fixes every vector orthogonal to `u` and `v₀`. -/
theorem cl104_rot_spectator (b : TreeN) (x : H p) (hu : B p (cl104U p g k) x = 𝟘)
    (hv : B p (ffLateralOut p g o) x = 𝟘) : ewBridgeOutletCell p g k b x = x := by
  unfold ewBridgeOutletCell
  rw [ff_foil_cell_reflect_spectator p g.node g.arity k g.out o o 𝟘 𝟙 _ hu hv,
    ff_foil_cell_reflect_spectator p g.node g.arity k g.out o o _ _ _ hu hv]

/-! ## The outlet step: first-step binding, global inverse, transport laws -/

include hko hki in
/-- Both lateral directions fix the third-child bank mode `u`. -/
theorem cl104_lateral_fix_u (r : Bool) : L p g r (cl104U p g k) = cl104U p g k := by
  have h := ff_lateral_other_cut_fixed p g r k hko hki (cl104U p g k)
  have hs : omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity k) (cl104U p g k) = cl104U p g k :=
    ff_buffer_read_same p g.node g.arity k o
  rw [hs] at h
  exact h

theorem cl104_coord_norm (b : TreeN) :
    (ffFoilAdjacentCoord b).2*(ffFoilAdjacentCoord b).2 +
      (-(ffFoilAdjacentCoord b).1)*(-(ffFoilAdjacentCoord b).1) = 𝟙 := by
  rw [neg_mul, mul_neg, neg_neg, add_comm]
  exact cl104_unit b

theorem cl104_zero_one_norm : (𝟘 : F)*𝟘+𝟙*𝟙 = 𝟙 := by
  rw [zero_mul, one_mul, zero_add]

include hko in
theorem cl104_cell_involutive (a c : F) (hn : a*a+c*c = 𝟙) (x : H p) :
    ffFoilCellReflect p g.node g.arity k g.out o o a c
      (ffFoilCellReflect p g.node g.arity k g.out o o a c x) = x := by
  unfold ffFoilCellReflect
  apply ff_outlet_rank_involutive
  rw [ff_foil_cell_mix_normal_pair p g.node g.arity k g.out (cl104_k_ne_out g k hko) o o a c, hn, mul_one]
  rfl

include hko in
/-- Unitarity of the outlet step (the draft's pairing law, re-proved without a child witness). -/
theorem cl104_step_pair (b : TreeN) (x y : H p) :
    B p (ewBridgeOutletStep p g k b x) (ewBridgeOutletStep p g k b y) = B p x y := by
  unfold ewBridgeOutletStep ewBridgeOutletCell
  rw [ff_lateral_limit_pair,
    ff_foil_cell_reflect_pair p g.node g.arity k g.out (cl104_k_ne_out g k hko) o o _ _ (cl104_coord_norm b),
    ff_foil_cell_reflect_pair p g.node g.arity k g.out (cl104_k_ne_out g k hko) o o 𝟘 𝟙 cl104_zero_one_norm]

include hko in
/-- Global inverse, left: `F⁻¹ (F x) = x` on the whole completion. -/
theorem cl104_inv_step (b : TreeN) (x : H p) :
    ewBridgeOutletInv p g k b (ewBridgeOutletStep p g k b x) = x := by
  unfold ewBridgeOutletInv ewBridgeOutletStep ewBridgeOutletCell
  have hl := ff_lateral_limit_inverse p g false
    (ffFoilCellReflect p g.node g.arity k g.out o o (ffFoilAdjacentCoord b).2 (-(ffFoilAdjacentCoord b).1)
      (ffFoilCellReflect p g.node g.arity k g.out o o 𝟘 𝟙 x))
  change ffLateralLimit p g true _ = _ at hl
  rw [hl, cl104_cell_involutive p g k hko _ _ (cl104_coord_norm b),
    cl104_cell_involutive p g k hko _ _ cl104_zero_one_norm]

include hko in
/-- Global inverse, right: `F (F⁻¹ x) = x` on the whole completion. -/
theorem cl104_step_inv (b : TreeN) (x : H p) :
    ewBridgeOutletStep p g k b (ewBridgeOutletInv p g k b x) = x := by
  unfold ewBridgeOutletInv ewBridgeOutletStep ewBridgeOutletCell
  rw [cl104_cell_involutive p g k hko _ _ cl104_zero_one_norm,
    cl104_cell_involutive p g k hko _ _ (cl104_coord_norm b)]
  exact ff_lateral_limit_inverse p g true x

theorem cl104_step_add (b : TreeN) (x y : H p) :
    ewBridgeOutletStep p g k b (A p x y) =
      A p (ewBridgeOutletStep p g k b x) (ewBridgeOutletStep p g k b y) := by
  unfold ewBridgeOutletStep ewBridgeOutletCell ffFoilCellReflect
  rw [ff_outlet_rank_add, ff_outlet_rank_add, ff_lateral_limit_add]

theorem cl104_step_scale (b : TreeN) (t : F) (x : H p) :
    ewBridgeOutletStep p g k b (S p t x) = S p t (ewBridgeOutletStep p g k b x) := by
  unfold ewBridgeOutletStep ewBridgeOutletCell ffFoilCellReflect
  rw [ff_outlet_rank_scale, ff_outlet_rank_scale, ff_lateral_limit_scale]

include hko hki in
/-- First-step binding: `F u = a u + β v₁` with the native two-tick coefficients `(a, β)`. -/
theorem cl104_step_u (b : TreeN) :
    ewBridgeOutletStep p g k b (cl104U p g k) =
      A p (S p (cl104A b) (cl104U p g k)) (S p (cl104Beta b) (ffLateralOut p g (TreeN.succ o))) := by
  unfold ewBridgeOutletStep
  rw [cl104_rot_u p g k hko, ff_lateral_limit_add, ff_lateral_limit_scale, ff_lateral_limit_scale,
    cl104_lateral_fix_u p g k hko hki, (ff_lateral_limit_arrows p g o).2.1]

include hko hki in
/-- The age-zero slot is the only place where outlet content meets `u` again. -/
theorem cl104_step_v0 (b : TreeN) :
    ewBridgeOutletStep p g k b (ffLateralOut p g o) =
      A p (S p (-cl104Beta b) (cl104U p g k)) (S p (cl104A b) (ffLateralOut p g (TreeN.succ o))) := by
  unfold ewBridgeOutletStep
  rw [cl104_rot_v p g k hko, ff_lateral_limit_add, ff_lateral_limit_scale, ff_lateral_limit_scale,
    cl104_lateral_fix_u p g k hko hki, (ff_lateral_limit_arrows p g o).2.1]

include hko in
/-- Transport on the outlet ladder: `F v_{j+1} = v_{j+2}`. -/
theorem cl104_step_vs (b j : TreeN) :
    ewBridgeOutletStep p g k b (ffLateralOut p g (TreeN.succ j)) = ffLateralOut p g (TreeN.succ (TreeN.succ j)) := by
  unfold ewBridgeOutletStep
  rw [cl104_rot_spectator p g k b _ (cl104_gUV p g k hko _)
    (cl104_gVVne p g o (TreeN.succ j) (fun h => TreeN.succ_ne_zero j h.symm))]
  exact (ff_lateral_limit_arrows p g (TreeN.succ j)).2.1

include hki in
/-- Inlet entry: `F w₀ = v₀`. -/
theorem cl104_step_w0 (b : TreeN) :
    ewBridgeOutletStep p g k b (ffLateralIn p g o) = ffLateralOut p g o := by
  unfold ewBridgeOutletStep
  rw [cl104_rot_spectator p g k b _ (cl104_gUW p g k hki _) (cl104_gVW p g o o)]
  exact (ff_lateral_limit_arrows p g o).1

include hki in
/-- Inlet transport: `F w_{j+1} = w_j`. -/
theorem cl104_step_ws (b j : TreeN) :
    ewBridgeOutletStep p g k b (ffLateralIn p g (TreeN.succ j)) = ffLateralIn p g j := by
  unfold ewBridgeOutletStep
  rw [cl104_rot_spectator p g k b _ (cl104_gUW p g k hki _) (cl104_gVW p g o _)]
  exact (ff_lateral_limit_arrows p g j).2.2.1

end Site

/-! ## Orbits, the outgoing subspace and exact no-return -/

/-- `Fⁿ x`. -/
def cl104Orbit (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b n : TreeN) (x : H p) : H p :=
  UnaryPath.iterate (ewBridgeOutletStep p g k b) n x

/-- `F⁻ⁿ x`. -/
def cl104OrbitInv (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b n : TreeN) (x : H p) : H p :=
  UnaryPath.iterate (ewBridgeOutletInv p g k b) n x

/-- The outgoing subspace: orthogonal to `u`, to `v₀` and to the whole inlet ladder. -/
def cl104Out (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (y : H p) : Prop :=
  B p (cl104U p g k) y = 𝟘 ∧ B p (ffLateralOut p g o) y = 𝟘 ∧ ∀ i, B p (ffLateralIn p g i) y = 𝟘

/-- The outlet tail `β Σ_{j=1}^{n} a^{n-j} v_j`, defined by its recursion. -/
def cl104Tail (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b : TreeN) : TreeN → H p
  | [] => Z p
  | _ :: n => A p (S p (cl104Beta b * cl104Pow (cl104A b) n) (ffLateralOut p g (TreeN.succ o)))
      (ewBridgeOutletStep p g k b (cl104Tail p g k b n))

theorem cl104_alg_lin1 (a q t X Y T : F) :
    q*(a*X + t*Y) + T = (a*q)*X + ((t*q)*Y + T) := by
  have hc : polyCheck (x1*(x0*x2 + x3*x4) + x5) ((x0*x1)*x2 + ((x3*x1)*x4 + x5)) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [a, q, X, t, Y, T]) hc

section Orbit
variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
  (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx)

theorem cl104_orbit_succ_right (f : H p → H p) (n : TreeN) (x : H p) :
    UnaryPath.iterate f (TreeN.succ n) x = UnaryPath.iterate f n (f x) := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change f (UnaryPath.iterate f (TreeN.succ n) x) = f (UnaryPath.iterate f n (f x))
    rw [ih]

theorem cl104_iterate_pair (f : H p → H p) (hf : ∀ x y, B p (f x) (f y) = B p x y) (n : TreeN) (x y : H p) :
    B p (UnaryPath.iterate f n x) (UnaryPath.iterate f n y) = B p x y := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change B p (f (UnaryPath.iterate f n x)) (f (UnaryPath.iterate f n y)) = _
    rw [hf, ih]

theorem cl104_out_add (x y : H p) (hx : cl104Out p g k x) (hy : cl104Out p g k y) :
    cl104Out p g k (A p x y) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [omegaHaarCompletion_pair_add_right, hx.1, hy.1, add_zero]
  · rw [omegaHaarCompletion_pair_add_right, hx.2.1, hy.2.1, add_zero]
  · rw [omegaHaarCompletion_pair_add_right, hx.2.2 i, hy.2.2 i, add_zero]

theorem cl104_out_scale (t : F) (x : H p) (hx : cl104Out p g k x) : cl104Out p g k (S p t x) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [omegaHaarCompletion_pair_scale_right, hx.1, mul_zero]
  · rw [omegaHaarCompletion_pair_scale_right, hx.2.1, mul_zero]
  · rw [omegaHaarCompletion_pair_scale_right, hx.2.2 i, mul_zero]

theorem cl104_out_zero : cl104Out p g k (Z p) :=
  ⟨omegaHaarCompletion_pair_zero_right p _, omegaHaarCompletion_pair_zero_right p _,
    fun _ => omegaHaarCompletion_pair_zero_right p _⟩

include hko in
theorem cl104_out_ladder (j : TreeN) : cl104Out p g k (ffLateralOut p g (TreeN.succ j)) :=
  ⟨cl104_gUV p g k hko _, cl104_gVVne p g o (TreeN.succ j) (fun h => TreeN.succ_ne_zero j h.symm),
    fun i => cl104_gWV p g i _⟩

/-- On the outgoing subspace the outlet step is the bare lateral transport. -/
theorem cl104_out_step (b : TreeN) (y : H p) (hy : cl104Out p g k y) :
    ewBridgeOutletStep p g k b y = L p g false y := by
  unfold ewBridgeOutletStep
  rw [cl104_rot_spectator p g k b y hy.1 hy.2.1]

include hko hki in
/-- The outgoing subspace is invariant: outgoing content never returns. -/
theorem cl104_out_invariant (b : TreeN) (y : H p) (hy : cl104Out p g k y) :
    cl104Out p g k (ewBridgeOutletStep p g k b y) := by
  rw [cl104_out_step p g k b y hy]
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [omegaHaarCompletion_pair_comm, ff_lateral_limit_adjoint, cl104_lateral_fix_u p g k hko hki,
      omegaHaarCompletion_pair_comm]
    exact hy.1
  · rw [omegaHaarCompletion_pair_comm, ff_lateral_limit_adjoint]
    change B p y (L p g true (ffLateralOut p g o)) = 𝟘
    rw [(ff_lateral_limit_arrows p g o).2.2.2.1, omegaHaarCompletion_pair_comm]
    exact hy.2.2 o
  · rw [omegaHaarCompletion_pair_comm, ff_lateral_limit_adjoint]
    change B p y (L p g true (ffLateralIn p g i)) = 𝟘
    rw [(ff_lateral_limit_arrows p g i).2.2.2.2.2, omegaHaarCompletion_pair_comm]
    exact hy.2.2 (TreeN.succ i)

include hko hki in
theorem cl104_tail_out (b n : TreeN) : cl104Out p g k (cl104Tail p g k b n) := by
  induction n with
  | nil => exact cl104_out_zero p g k
  | cons h n ih =>
    exact cl104_out_add p g k _ _ (cl104_out_scale p g k _ _ (cl104_out_ladder p g k hko o))
      (cl104_out_invariant p g k hko hki b _ ih)

include hko hki in
/-- Exact finite orbit: `Fⁿ u = aⁿ u + tailₙ`. -/
theorem cl104_orbit_u (b n : TreeN) :
    cl104Orbit p g k b n (cl104U p g k) =
      A p (S p (cl104Pow (cl104A b) n) (cl104U p g k)) (cl104Tail p g k b n) := by
  induction n with
  | nil =>
    apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (cl104U p g k) = B p z (A p (S p 𝟙 (cl104U p g k)) (Z p))
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_zero_right, one_mul, add_zero]
  | cons h n ih =>
    cases h
    change ewBridgeOutletStep p g k b (cl104Orbit p g k b n (cl104U p g k)) =
      A p (S p (cl104A b * cl104Pow (cl104A b) n) (cl104U p g k))
        (A p (S p (cl104Beta b * cl104Pow (cl104A b) n) (ffLateralOut p g (TreeN.succ o)))
          (ewBridgeOutletStep p g k b (cl104Tail p g k b n)))
    rw [ih, cl104_step_add, cl104_step_scale, cl104_step_u p g k hko hki]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right]
    exact cl104_alg_lin1 _ _ _ _ _ _

/-! ## Cut read, energy ledger, exact no-return -/

local notation "Cut" => omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity k)

theorem cl104_cut_u : Cut (cl104U p g k) = cl104U p g k := ff_buffer_read_same p g.node g.arity k o

include hko in
theorem cl104_cut_v (j : TreeN) : Cut (ffLateralOut p g j) = Z p :=
  ff_buffer_read_cross p g.node g.arity k g.out hko j

include hki in
theorem cl104_cut_w (j : TreeN) : Cut (ffLateralIn p g j) = Z p :=
  ff_buffer_read_cross p g.node g.arity k g.inlet hki j

include hko hki in
/-- Exact no-return: on the outgoing subspace every later step leaves both the read of the
third-child bank and the `u`-coordinate unchanged. -/
theorem cl104_no_return (b : TreeN) (y : H p) (hy : cl104Out p g k y) (m : TreeN) :
    cl104Out p g k (cl104Orbit p g k b m y) ∧ Cut (cl104Orbit p g k b m y) = Cut y ∧
      B p (cl104U p g k) (cl104Orbit p g k b m y) = 𝟘 := by
  have hm : cl104Out p g k (cl104Orbit p g k b m y) ∧ Cut (cl104Orbit p g k b m y) = Cut y := by
    induction m with
    | nil => exact ⟨hy, rfl⟩
    | cons h m ih =>
      cases h
      change cl104Out p g k (ewBridgeOutletStep p g k b (cl104Orbit p g k b m y)) ∧
        Cut (ewBridgeOutletStep p g k b (cl104Orbit p g k b m y)) = Cut y
      refine ⟨cl104_out_invariant p g k hko hki b _ ih.1, ?_⟩
      rw [cl104_out_step p g k b _ ih.1, ff_lateral_other_cut_unchanged p g false k hko hki, ih.2]
  exact ⟨hm.1, hm.2, hm.1.1⟩

include hko hki in
theorem cl104_cut_tail (b n : TreeN) : Cut (cl104Tail p g k b n) = Z p := by
  induction n with
  | nil => exact omegaHaarCompletion_reminimize_zero p _
  | cons h n ih =>
    change Cut (A p (S p (cl104Beta b * cl104Pow (cl104A b) n) (ffLateralOut p g (TreeN.succ o)))
      (ewBridgeOutletStep p g k b (cl104Tail p g k b n))) = Z p
    rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale, cl104_cut_v p g k hko,
      omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_zero_add,
      cl104_out_step p g k b _ (cl104_tail_out p g k hko hki b n),
      ff_lateral_other_cut_unchanged p g false k hko hki, ih]

include hko hki in
/-- The third-child bank read of the orbit decays exactly: `C Fⁿ u = aⁿ u`. -/
theorem cl104_cut_orbit_u (b n : TreeN) :
    Cut (cl104Orbit p g k b n (cl104U p g k)) = S p (cl104Pow (cl104A b) n) (cl104U p g k) := by
  rw [cl104_orbit_u p g k hko hki, omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
    cl104_cut_u, cl104_cut_tail p g k hko hki, omegaHaarCompletion_add_zero]

include hko in
theorem cl104_orbit_pair (b n : TreeN) (x y : H p) :
    B p (cl104Orbit p g k b n x) (cl104Orbit p g k b n y) = B p x y :=
  cl104_iterate_pair p _ (cl104_step_pair p g k hko b) n x y

theorem cl104_alg_solve (x y : F) (h : x + y = 𝟙) : y = 𝟙 + -x := by
  rw [← h, add_comm x y, add_assoc, add_neg_cancel, add_zero]

include hko hki in
/-- Energy ledger: the tail carries exactly `1 − a²ⁿ`. -/
theorem cl104_tail_energy (b n : TreeN) :
    B p (cl104Tail p g k b n) (cl104Tail p g k b n) =
      𝟙 + -(cl104Pow (cl104A b) n * cl104Pow (cl104A b) n) := by
  have h := cl104_orbit_pair p g k hko b n (cl104U p g k) (cl104U p g k)
  rw [cl104_gUU, cl104_orbit_u p g k hko hki] at h
  have ht := (cl104_tail_out p g k hko hki b n).1
  have ht' : B p (cl104Tail p g k b n) (cl104U p g k) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]; exact ht
  simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right, cl104_gUU, ht, ht',
    mul_zero, mul_one, add_zero, zero_add] at h
  exact cl104_alg_solve _ _ h

include hko hki in
/-- Forward autocorrelation `⟨u, Fⁿ u⟩ = aⁿ`. -/
theorem cl104_autocorr_fwd (b n : TreeN) :
    B p (cl104U p g k) (cl104Orbit p g k b n (cl104U p g k)) = cl104Pow (cl104A b) n := by
  rw [cl104_orbit_u p g k hko hki, omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    cl104_gUU, (cl104_tail_out p g k hko hki b n).1, mul_one, add_zero]

include hko in
theorem cl104_orbit_orbitInv (b n : TreeN) (x : H p) :
    cl104Orbit p g k b n (cl104OrbitInv p g k b n x) = x := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    unfold cl104Orbit cl104OrbitInv
    change UnaryPath.iterate (ewBridgeOutletStep p g k b) (TreeN.succ n)
      (ewBridgeOutletInv p g k b (cl104OrbitInv p g k b n x)) = x
    rw [cl104_orbit_succ_right]
    change UnaryPath.iterate (ewBridgeOutletStep p g k b) n
      (ewBridgeOutletStep p g k b (ewBridgeOutletInv p g k b (cl104OrbitInv p g k b n x))) = x
    rw [cl104_step_inv p g k hko]
    exact ih

include hko hki in
/-- Backward autocorrelation `⟨u, F⁻ⁿ u⟩ = aⁿ`; together: `⟨u, Fᵐ u⟩ = a^{|m|}` on all integer times. -/
theorem cl104_autocorr_bwd (b n : TreeN) :
    B p (cl104U p g k) (cl104OrbitInv p g k b n (cl104U p g k)) = cl104Pow (cl104A b) n := by
  rw [← cl104_orbit_pair p g k hko b n, cl104_orbit_orbitInv p g k hko, omegaHaarCompletion_pair_comm]
  exact cl104_autocorr_fwd p g k hko hki b n

/-! ## Incoming energy: the counterexample -/

include hko hki in
/-- Content entering through the age-zero slot is invisible to the cut, yet one step later it is
read with amplitude `−β ≠ 0`: without the outgoing hypothesis there is no no-return law. -/
theorem cl104_incoming_counterexample (b : TreeN) :
    Cut (ffLateralOut p g o) = Z p ∧
    Cut (ewBridgeOutletStep p g k b (ffLateralOut p g o)) = S p (-cl104Beta b) (cl104U p g k) ∧
    S p (-cl104Beta b) (cl104U p g k) ≠ Z p := by
  refine ⟨cl104_cut_v p g k hko o, ?_, ?_⟩
  · rw [cl104_step_v0 p g k hko hki, omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale, cl104_cut_u, cl104_cut_v p g k hko,
      omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_add_zero]
  · intro h
    have hh := congrArg (B p (cl104U p g k)) h
    rw [omegaHaarCompletion_pair_scale_right, cl104_gUU, mul_one, omegaHaarCompletion_pair_zero_right] at hh
    exact (cl104_return_witness p b ⟨TreeN.zero, TreeN.zero_lt_succ _⟩).2.2 hh

include hko hki in
/-- The same failure from the inlet: `w₀` is dark, `F² w₀` is read with amplitude `−β`. -/
theorem cl104_inlet_counterexample (b : TreeN) :
    Cut (ffLateralIn p g o) = Z p ∧
    Cut (ewBridgeOutletStep p g k b (ewBridgeOutletStep p g k b (ffLateralIn p g o))) =
      S p (-cl104Beta b) (cl104U p g k) := by
  refine ⟨cl104_cut_w p g k hki o, ?_⟩
  rw [cl104_step_w0 p g k hki]
  exact (cl104_incoming_counterexample p g k hko hki b).2.1

/-! ## Integer Gram identities for the orbit of `v₁` -/

include hko in
theorem cl104_orbit_v1 (b j : TreeN) :
    cl104Orbit p g k b j (ffLateralOut p g (TreeN.succ o)) = ffLateralOut p g (TreeN.succ j) := by
  induction j with
  | nil => rfl
  | cons h j ih =>
    cases h
    change ewBridgeOutletStep p g k b (cl104Orbit p g k b j (ffLateralOut p g (TreeN.succ o))) = _
    rw [ih, cl104_step_vs p g k hko]
    rfl

include hko in
theorem cl104_inv_pair (b : TreeN) (x y : H p) :
    B p (ewBridgeOutletInv p g k b x) (ewBridgeOutletInv p g k b y) = B p x y := by
  rw [← cl104_step_pair p g k hko b, cl104_step_inv p g k hko, cl104_step_inv p g k hko]

include hko in
theorem cl104_move_inv (b : TreeN) (y z : H p) :
    B p y (ewBridgeOutletInv p g k b z) = B p (ewBridgeOutletStep p g k b y) z := by
  rw [← cl104_step_pair p g k hko b y, cl104_step_inv p g k hko]

theorem cl104_succ_ne (m n : TreeN) (h : m ≠ n) : TreeN.succ m ≠ TreeN.succ n :=
  fun he => h (List.cons.inj he).2

include hko in
/-- Forward orthonormality `⟨Fᵐ v₁, Fⁿ v₁⟩ = δₘₙ` (off-diagonal part). -/
theorem cl104_gram_fwd (b m n : TreeN) (h : m ≠ n) :
    B p (cl104Orbit p g k b m (ffLateralOut p g (TreeN.succ o)))
      (cl104Orbit p g k b n (ffLateralOut p g (TreeN.succ o))) = 𝟘 := by
  rw [cl104_orbit_v1 p g k hko, cl104_orbit_v1 p g k hko]
  exact cl104_gVVne p g _ _ (cl104_succ_ne m n h)

include hko in
theorem cl104_gram_fwd_diag (b m : TreeN) :
    B p (cl104Orbit p g k b m (ffLateralOut p g (TreeN.succ o)))
      (cl104Orbit p g k b m (ffLateralOut p g (TreeN.succ o))) = 𝟙 := by
  rw [cl104_orbit_v1 p g k hko]
  exact cl104_gVV p g _

include hko in
/-- Mixed orthogonality `⟨Fᵐ v₁, F^{-(n+1)} v₁⟩ = 0`. -/
theorem cl104_gram_mixed (b m n : TreeN) :
    B p (cl104Orbit p g k b m (ffLateralOut p g (TreeN.succ o)))
      (cl104OrbitInv p g k b (TreeN.succ n) (ffLateralOut p g (TreeN.succ o))) = 𝟘 := by
  induction n generalizing m with
  | nil =>
    change B p _ (ewBridgeOutletInv p g k b (ffLateralOut p g (TreeN.succ o))) = 𝟘
    rw [cl104_move_inv p g k hko]
    change B p (cl104Orbit p g k b (TreeN.succ m) (ffLateralOut p g (TreeN.succ o))) _ = 𝟘
    exact cl104_gram_fwd p g k hko b (TreeN.succ m) o (TreeN.succ_ne_zero m)
  | cons h n ih =>
    cases h
    change B p _ (ewBridgeOutletInv p g k b (cl104OrbitInv p g k b (TreeN.succ n) _)) = 𝟘
    rw [cl104_move_inv p g k hko]
    exact ih (TreeN.succ m)

include hko in
theorem cl104_gram_bwd_diag (b m : TreeN) :
    B p (cl104OrbitInv p g k b m (ffLateralOut p g (TreeN.succ o)))
      (cl104OrbitInv p g k b m (ffLateralOut p g (TreeN.succ o))) = 𝟙 := by
  unfold cl104OrbitInv
  rw [cl104_iterate_pair p _ (cl104_inv_pair p g k hko b)]
  exact cl104_gVV p g _

include hko in
/-- Backward orthonormality `⟨F⁻ᵐ v₁, F⁻ⁿ v₁⟩ = 0` for `m ≠ n`. With the forward and mixed laws,
`eⱼ := Fʲ v₁` is orthonormal over all integer times `j`. -/
theorem cl104_gram_bwd (b m n : TreeN) (h : m ≠ n) :
    B p (cl104OrbitInv p g k b m (ffLateralOut p g (TreeN.succ o)))
      (cl104OrbitInv p g k b n (ffLateralOut p g (TreeN.succ o))) = 𝟘 := by
  induction m generalizing n with
  | nil =>
    cases n with
    | nil => exact absurd rfl h
    | cons hn n =>
      cases hn
      exact cl104_gram_mixed p g k hko b o n
  | cons hm m ih =>
    cases hm
    cases n with
    | nil =>
      rw [omegaHaarCompletion_pair_comm]
      exact cl104_gram_mixed p g k hko b o m
    | cons hn n =>
      cases hn
      change B p (ewBridgeOutletInv p g k b (cl104OrbitInv p g k b m _))
        (ewBridgeOutletInv p g k b (cl104OrbitInv p g k b n _)) = 𝟘
      rw [cl104_inv_pair p g k hko]
      exact ih n (fun he => h (by rw [he]))

/-! ## Minimality of the dilation -/

include hko in
theorem cl104_inv_add (b : TreeN) (x y : H p) :
    ewBridgeOutletInv p g k b (A p x y) = A p (ewBridgeOutletInv p g k b x) (ewBridgeOutletInv p g k b y) := by
  have h : ewBridgeOutletStep p g k b (A p (ewBridgeOutletInv p g k b x) (ewBridgeOutletInv p g k b y)) = A p x y := by
    rw [cl104_step_add, cl104_step_inv p g k hko, cl104_step_inv p g k hko]
  rw [← h, cl104_inv_step p g k hko]

include hko in
theorem cl104_inv_scale (b : TreeN) (t : F) (x : H p) :
    ewBridgeOutletInv p g k b (S p t x) = S p t (ewBridgeOutletInv p g k b x) := by
  have h : ewBridgeOutletStep p g k b (S p t (ewBridgeOutletInv p g k b x)) = S p t x := by
    rw [cl104_step_scale, cl104_step_inv p g k hko]
  rw [← h, cl104_inv_step p g k hko]

theorem cl104_iterate_add (f : H p → H p) (hf : ∀ x y, f (A p x y) = A p (f x) (f y)) (n : TreeN) (x y : H p) :
    UnaryPath.iterate f n (A p x y) = A p (UnaryPath.iterate f n x) (UnaryPath.iterate f n y) := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change f (UnaryPath.iterate f n (A p x y)) = _
    rw [ih, hf]
    rfl

theorem cl104_iterate_scale (f : H p → H p) (hf : ∀ t x, f (S p t x) = S p t (f x)) (n : TreeN) (t : F) (x : H p) :
    UnaryPath.iterate f n (S p t x) = S p t (UnaryPath.iterate f n x) := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change f (UnaryPath.iterate f n (S p t x)) = _
    rw [ih, hf]
    rfl

theorem cl104_alg_lin2 (a t X Y : F) : t*Y = (a*X + t*Y) + (-a)*X := by
  have hc : polyCheck (x1*x3) ((x0*x2 + x1*x3) + (-x0)*x2) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a, t, X, Y]) hc

include hko hki in
/-- `v₁` lies in the span of `u` and `F u`: `β v₁ = F u − a u`. -/
theorem cl104_v1_generated (b : TreeN) :
    S p (cl104Beta b) (ffLateralOut p g (TreeN.succ o)) =
      A p (ewBridgeOutletStep p g k b (cl104U p g k)) (S p (-cl104A b) (cl104U p g k)) := by
  rw [cl104_step_u p g k hko hki]
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right]
  exact cl104_alg_lin2 _ _ _ _

include hko hki in
/-- Every forward orbit vector `eⱼ = Fʲ v₁` lies in the span of the orbit of `u`:
`β eⱼ = F^{j+1} u − a Fʲ u`. -/
theorem cl104_ej_generated (b j : TreeN) :
    S p (cl104Beta b) (cl104Orbit p g k b j (ffLateralOut p g (TreeN.succ o))) =
      A p (cl104Orbit p g k b (TreeN.succ j) (cl104U p g k)) (S p (-cl104A b) (cl104Orbit p g k b j (cl104U p g k))) := by
  unfold cl104Orbit
  rw [← cl104_iterate_scale p _ (cl104_step_scale p g k b), cl104_v1_generated p g k hko hki,
    cl104_iterate_add p _ (cl104_step_add p g k b), cl104_iterate_scale p _ (cl104_step_scale p g k b),
    cl104_orbit_succ_right]

theorem cl104_alg_lin3 (a t X Y W : F) (h : X = a*Y + t*W) : t*W = X + (-a)*Y := by
  rw [h]
  have hc : polyCheck (x1*x3) ((x0*x2 + x1*x3) + (-x0)*x2) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a, t, Y, W]) hc

include hko hki in
/-- Backward generation: `β e_{-(j+1)} = F⁻ʲ u − a F^{-(j+1)} u`. -/
theorem cl104_ebwd_generated (b j : TreeN) :
    S p (cl104Beta b) (cl104OrbitInv p g k b (TreeN.succ j) (ffLateralOut p g (TreeN.succ o))) =
      A p (cl104OrbitInv p g k b j (cl104U p g k)) (S p (-cl104A b) (cl104OrbitInv p g k b (TreeN.succ j) (cl104U p g k))) := by
  have h0 : cl104U p g k = A p (S p (cl104A b) (ewBridgeOutletInv p g k b (cl104U p g k)))
      (S p (cl104Beta b) (ewBridgeOutletInv p g k b (ffLateralOut p g (TreeN.succ o)))) := by
    rw [← cl104_inv_scale p g k hko, ← cl104_inv_scale p g k hko, ← cl104_inv_add p g k hko,
      ← cl104_step_u p g k hko hki, cl104_inv_step p g k hko]
  have h1 : S p (cl104Beta b) (ewBridgeOutletInv p g k b (ffLateralOut p g (TreeN.succ o))) =
      A p (cl104U p g k) (S p (-cl104A b) (ewBridgeOutletInv p g k b (cl104U p g k))) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hz := congrArg (B p z) h0
    simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right] at hz ⊢
    exact cl104_alg_lin3 _ _ _ _ _ hz
  unfold cl104OrbitInv
  rw [cl104_orbit_succ_right, cl104_orbit_succ_right,
    ← cl104_iterate_scale p _ (cl104_inv_scale p g k hko b), h1,
    cl104_iterate_add p _ (cl104_inv_add p g k hko b), cl104_iterate_scale p _ (cl104_inv_scale p g k hko b)]

/-- Partial reconstruction sums `Σ_{m<N} β a^m e_{-(m+1)}`. -/
def cl104Recon (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b : TreeN) : TreeN → H p
  | [] => Z p
  | _ :: n => A p (cl104Recon p g k b n)
      (S p (cl104Beta b * cl104Pow (cl104A b) n) (cl104OrbitInv p g k b (TreeN.succ n) (ffLateralOut p g (TreeN.succ o))))

theorem cl104_alg_recon (sx q t a e gN gS : F) (h : t*e = gN + (-a)*gS) :
    sx + q*gN = (sx + (t*q)*e) + (a*q)*gS := by
  have hc : polyCheck (x0 + x1*x4) ((x0 + (x2*x1)*x3) + (x5*x1)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) +
      x1*((x4 + (-x5)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) + -(x2*x3))) = true := by
    decide +kernel
  have hh := polyCheck_sound (ρ := lookup [sx, q, t, e, gN, a, gS]) hc
  refine hh.trans ?_
  change ((sx + (t*q)*e) + (a*q)*gS) + q*((gN + (-a)*gS) + -(t*e)) = _
  rw [← h, add_neg_cancel, mul_zero, add_zero]

include hko hki in
/-- Reconstruction of `u` from the past orbit of `v₁`:
`u = Σ_{m<N} β a^m e_{-(m+1)} + a^N F^{-N} u`. -/
theorem cl104_reconstruction (b n : TreeN) :
    cl104U p g k = A p (cl104Recon p g k b n) (S p (cl104Pow (cl104A b) n) (cl104OrbitInv p g k b n (cl104U p g k))) := by
  induction n with
  | nil =>
    apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (cl104U p g k) = B p z (A p (Z p) (S p 𝟙 (cl104U p g k)))
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_zero_right, one_mul, zero_add]
  | cons h n ih =>
    cases h
    refine ih.trans ?_
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hz := congrArg (B p z) (cl104_ebwd_generated p g k hko hki b n)
    change B p z (A p (cl104Recon p g k b n) (S p (cl104Pow (cl104A b) n) (cl104OrbitInv p g k b n (cl104U p g k)))) =
      B p z (A p (A p (cl104Recon p g k b n)
        (S p (cl104Beta b * cl104Pow (cl104A b) n) (cl104OrbitInv p g k b (TreeN.succ n) (ffLateralOut p g (TreeN.succ o)))))
        (S p (cl104A b * cl104Pow (cl104A b) n) (cl104OrbitInv p g k b (TreeN.succ n) (cl104U p g k))))
    simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right] at hz ⊢
    exact cl104_alg_recon _ _ _ _ _ _ _ hz

include hko in
/-- The reconstruction remainder carries energy exactly `a^{2N}`. -/
theorem cl104_remainder_energy (b n : TreeN) :
    B p (S p (cl104Pow (cl104A b) n) (cl104OrbitInv p g k b n (cl104U p g k)))
      (S p (cl104Pow (cl104A b) n) (cl104OrbitInv p g k b n (cl104U p g k))) =
      cl104Pow (cl104A b) n * cl104Pow (cl104A b) n := by
  rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right]
  unfold cl104OrbitInv
  rw [cl104_iterate_pair p _ (cl104_inv_pair p g k hko b), cl104_gUU, mul_one]

/-! ## Obstruction for the cut commutant -/

include hko hki in
/-- The outlet step does not commute with the third-child bank cut: `C F u = a u` but
`F C u = a u + β v₁`. Hence `F` (and the cell `R`) lies outside the commutant of this cut; any
generation of the rank reflections must use operators that do not commute with it. -/
theorem cl104_step_not_commute_cut (b : TreeN) :
    Cut (ewBridgeOutletStep p g k b (cl104U p g k)) ≠ ewBridgeOutletStep p g k b (Cut (cl104U p g k)) := by
  intro h
  rw [cl104_cut_u, cl104_step_u p g k hko hki, omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_scale, cl104_cut_u,
    cl104_cut_v p g k hko, omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_add_zero] at h
  have hh := congrArg (B p (ffLateralOut p g (TreeN.succ o))) h
  simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    cl104_gVU p g k hko, cl104_gVV, mul_zero, mul_one, zero_add] at hh
  exact cl104_beta_ne_zero b hh.symm

include hko in
/-- The same obstruction for the cell rotation itself, on the age-zero slot. -/
theorem cl104_cell_not_commute_cut (b : TreeN) :
    Cut (ewBridgeOutletCell p g k b (cl104U p g k)) ≠ ewBridgeOutletCell p g k b (Cut (cl104U p g k)) := by
  intro h
  rw [cl104_cut_u, cl104_rot_u p g k hko, omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_scale, cl104_cut_u,
    cl104_cut_v p g k hko, omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_add_zero] at h
  have hh := congrArg (B p (ffLateralOut p g o)) h
  simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    cl104_gVU p g k hko, cl104_gVV, mul_zero, mul_one, zero_add] at hh
  exact cl104_beta_ne_zero b hh.symm

end Orbit

/-! ## Binding of the first step to the actual foil two-tick -/

/-- The outlet cell `R` realises on `span{u, v₀}` exactly the matrix that the actual foil response
realises over two ticks on the base/dark chart: same `(a, β)`, same orientation. -/
theorem cl104_first_step_binding (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) cl104Two
        (ffFoilAdjacentChart p b c x y) =
      ffFoilAdjacentChart p b c (cl104A b * x + -(cl104Beta b * y)) (cl104Beta b * x + cl104A b * y) ∧
    ewBridgeOutletCell p g k b (cl104U p g k) =
      A p (S p (cl104A b) (cl104U p g k)) (S p (cl104Beta b) (ffLateralOut p g o)) ∧
    ewBridgeOutletCell p g k b (ffLateralOut p g o) =
      A p (S p (-cl104Beta b) (cl104U p g k)) (S p (cl104A b) (ffLateralOut p g o)) :=
  ⟨cl104_two_tick_chart p b c x y, cl104_rot_u p g k hko b, cl104_rot_v p g k hko b⟩

/-! ## Constructive existence of the bank geometry with a third child -/

/-- A lateral site of arity three: outlet child `0`, inlet child `1`. -/
def cl104WitnessSite : FFLateralSite where
  z := ⟨TreeN.zero, TreeN.zero, Or.inl rfl⟩
  height := TreeN.succ TreeN.zero
  side := TreeN.succ_ne_zero TreeN.zero
  address := []
  arity := TreeN.succ TreeN.zero
  out := ⟨TreeN.zero, TreeN.zero_lt_succ _⟩
  inlet := ⟨TreeN.succ TreeN.zero,
    TreeN.lt_trans (TreeN.lt_cons_self _ _) (TreeN.lt_cons_self _ _)⟩
  separate := fun h => TreeN.succ_ne_zero TreeN.zero h.symm

/-- The third child `2` of the witness site. -/
def cl104WitnessChild : Child (r248Arity cl104WitnessSite.arity) :=
  ⟨TreeN.succ (TreeN.succ TreeN.zero), TreeN.lt_cons_self _ _⟩

theorem cl104_witness_separate :
    cl104WitnessChild.idx ≠ cl104WitnessSite.out.idx ∧ cl104WitnessChild.idx ≠ cl104WitnessSite.inlet.idx :=
  ⟨TreeN.succ_ne_zero _, fun h => TreeN.succ_ne_zero TreeN.zero (List.cons.inj h).2⟩

/-- Existence: the full outlet law set is realised at an explicit site, for every foil depth. -/
theorem cl104_outlet_exists (p : N) (b : TreeN) :
    ∃ (g : FFLateralSite) (k : Child (r248Arity g.arity)),
      k.idx ≠ g.out.idx ∧ k.idx ≠ g.inlet.idx ∧
      ewBridgeOutletStep p g k b (cl104U p g k) =
        A p (S p (cl104A b) (cl104U p g k)) (S p (cl104Beta b) (ffLateralOut p g (TreeN.succ TreeN.zero))) ∧
      (∀ x, ewBridgeOutletInv p g k b (ewBridgeOutletStep p g k b x) = x) ∧
      (∀ x, ewBridgeOutletStep p g k b (ewBridgeOutletInv p g k b x) = x) :=
  ⟨cl104WitnessSite, cl104WitnessChild, cl104_witness_separate.1, cl104_witness_separate.2,
    cl104_step_u p _ _ cl104_witness_separate.1 cl104_witness_separate.2 b,
    cl104_inv_step p _ _ cl104_witness_separate.1 b,
    cl104_step_inv p _ _ cl104_witness_separate.1 b⟩

/-! ## Quantitative density of the past orbit (Bernoulli bound, in `QStar`) -/

/-- Rational powers. -/
def cl104PowQ (a : QStar) (n : TreeN) : QStar := UnaryPath.iterate (fun z => a * z) n 𝟙

/-- The rational transfer amplitude `a = 1 − 8 λ (1 − λ)`. -/
def cl104AQ (b : TreeN) : QStar :=
  𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) * (ffGapAdjacent b * (𝟙 + -ffGapAdjacent b)))

theorem cl104_a_rational (b : TreeN) : cl104A b = ofQ (cl104AQ b) := by
  rw [cl104_a_closed]
  unfold cl104AQ
  simp only [ofQ_add, ofQ_mul, ofQ_neg, ofQ_one]

theorem cl104_powQ_ofQ (a : QStar) (n : TreeN) : ofQ (cl104PowQ a n) = cl104Pow (ofQ a) n := by
  induction n with
  | nil => exact ofQ_one
  | cons h n ih =>
    change ofQ (a * cl104PowQ a n) = ofQ a * cl104Pow (ofQ a) n
    rw [ofQ_mul, ih]

theorem cl104_powQ_nonneg (r : QStar) (hr : 𝟘 ≤ r) (n : TreeN) : 𝟘 ≤ cl104PowQ r n := by
  induction n with
  | nil => exact zero_le_one
  | cons h n ih => exact mul_nonneg hr ih

theorem cl104_powQ_mul (x y : QStar) (n : TreeN) : cl104PowQ (x*y) n = cl104PowQ x n * cl104PowQ y n := by
  induction n with
  | nil => exact (mul_one 𝟙).symm
  | cons h n ih =>
    change (x*y) * cl104PowQ (x*y) n = (x * cl104PowQ x n) * (y * cl104PowQ y n)
    rw [ih]
    have hc : polyCheck ((x0*x1)*(x2*x3)) ((x0*x2)*(x1*x3)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x, y, cl104PowQ x n, cl104PowQ y n]) hc

theorem cl104_le_sub_nonneg (x y : QStar) (hy : 𝟘 ≤ y) : x + -y ≤ x := by
  have h := add_le_add_left x (neg_le_neg hy)
  rw [neg_zero, add_zero] at h
  exact h

/-- Bernoulli: `(1 − t)ⁿ (1 + n t) ≤ 1` for `0 ≤ t` and `0 ≤ 1 − t`. -/
theorem cl104_bernoulli (t : QStar) (ht : 𝟘 ≤ t) (ht1 : 𝟘 ≤ 𝟙 + -t) (n : TreeN) :
    cl104PowQ (𝟙 + -t) n * (𝟙 + natCast n * t) ≤ 𝟙 := by
  induction n with
  | nil =>
    change (𝟙 : QStar) * (𝟙 + 𝟘 * t) ≤ 𝟙
    rw [zero_mul, add_zero, one_mul]
    exact le_refl _
  | cons h n ih =>
    cases h
    change ((𝟙 + -t) * cl104PowQ (𝟙 + -t) n) * (𝟙 + (𝟙 + natCast n) * t) ≤ 𝟙
    have he : ((𝟙 + -t) * cl104PowQ (𝟙 + -t) n) * (𝟙 + (𝟙 + natCast n) * t) =
        cl104PowQ (𝟙 + -t) n * (𝟙 + natCast n * t) +
          -(cl104PowQ (𝟙 + -t) n * ((𝟙 + natCast n) * (t * t))) := by
      have hc : polyCheck (((PE.one + -x0) * x1) * (PE.one + (PE.one + x2) * x0))
          (x1 * (PE.one + x2 * x0) + -(x1 * ((PE.one + x2) * (x0 * x0)))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [t, cl104PowQ (𝟙 + -t) n, natCast n]) hc
    rw [he]
    have h1n : (𝟘 : QStar) ≤ 𝟙 + natCast n := by
      have h := add_le_add (zero_le_one (K := QStar)) (natCast_nonneg (K := QStar) n)
      rwa [add_zero] at h
    have hn : 𝟘 ≤ cl104PowQ (𝟙 + -t) n * ((𝟙 + natCast n) * (t * t)) :=
      mul_nonneg (cl104_powQ_nonneg _ ht1 n) (mul_nonneg h1n (mul_nonneg ht ht))
    exact le_trans (cl104_le_sub_nonneg _ _ hn) ih

theorem cl104_one_sub_betaSq (b : TreeN) : 𝟙 + -cl104BetaSqQ b = cl104AQ b * cl104AQ b := by
  unfold cl104BetaSqQ cl104AQ
  have hc : polyCheck (PE.one + -((((PE.one+PE.one)*(PE.one+PE.one))*((PE.one+PE.one)*(PE.one+PE.one))) *
        (x0 * (PE.one + -x0)) * ((PE.one + -((PE.one+PE.one)*x0)) * (PE.one + -((PE.one+PE.one)*x0)))))
      ((PE.one + -(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one))) * (x0 * (PE.one + -x0)))) *
        (PE.one + -(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one))) * (x0 * (PE.one + -x0))))) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc

/-- Quantitative minimality: the reconstruction remainder of `u` has the rational energy
`r_N = a^{2N}`, and `r_N · (1 + N β²) ≤ 1` with `β² > 0` rational. Hence the past orbit
`{e_{-(m+1)}}` of `v₁` approximates `u` at rate `1/(1 + N β²)`. -/
theorem cl104_remainder_decay (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (b n : TreeN) :
    B p (S p (cl104Pow (cl104A b) n) (cl104OrbitInv p g k b n (cl104U p g k)))
        (S p (cl104Pow (cl104A b) n) (cl104OrbitInv p g k b n (cl104U p g k))) =
      ofQ (cl104PowQ (cl104AQ b) n * cl104PowQ (cl104AQ b) n) ∧
    (cl104PowQ (cl104AQ b) n * cl104PowQ (cl104AQ b) n) * (𝟙 + natCast n * cl104BetaSqQ b) ≤ 𝟙 ∧
    (𝟘 : QStar) < cl104BetaSqQ b := by
  refine ⟨?_, ?_, cl104_beta_sq_pos b⟩
  · rw [cl104_remainder_energy p g k hko b n, ofQ_mul, cl104_powQ_ofQ, cl104_a_rational]
  · rw [← cl104_powQ_mul, ← cl104_one_sub_betaSq]
    have ht1 : (𝟘 : QStar) ≤ 𝟙 + -cl104BetaSqQ b := by
      rw [cl104_one_sub_betaSq]; exact mul_self_nonneg _
    exact cl104_bernoulli _ (le_of_lt (cl104_beta_sq_pos b)) ht1 n

end LocalStar.Rootless
