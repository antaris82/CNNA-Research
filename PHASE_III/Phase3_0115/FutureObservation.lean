import Phase3_0115.PrimitiveObservation
import Phase3_0115.RegionalCoherence
import Phase3_0114.AxisBridge
import Phase3_0114.StateReduction
import Phase3_0105.Trace

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

def p3dmPullWord : List OmegaHaarAnchorIndex → R181ResponseExpr → R181ResponseExpr
  | [], X => X
  | a :: w, X => cnnaPrimitivePullback a (p3dmPullWord w X)

def p3dmFutureEqual (R : R185Region)
    (F G : R181ResponseExpr → TreeR QStar) : Prop :=
  ∀ w X, r185RegionExpr R X → F (p3dmPullWord w X) = G (p3dmPullWord w X)

theorem p3dm_future_refl (R : R185Region) (F : R181ResponseExpr → TreeR QStar) :
    p3dmFutureEqual R F F := fun _ _ _ => rfl

theorem p3dm_future_symm (R : R185Region) (F G : R181ResponseExpr → TreeR QStar)
    (h : p3dmFutureEqual R F G) : p3dmFutureEqual R G F :=
  fun w X hX => (h w X hX).symm

theorem p3dm_future_trans (R : R185Region) (F G J : R181ResponseExpr → TreeR QStar)
    (h : p3dmFutureEqual R F G) (k : p3dmFutureEqual R G J) : p3dmFutureEqual R F J :=
  fun w X hX => (h w X hX).trans (k w X hX)

theorem p3dm_future_now (R : R185Region) (F G : R181ResponseExpr → TreeR QStar)
    (h : p3dmFutureEqual R F G) (X : R181ResponseExpr) (hX : r185RegionExpr R X) :
    F X = G X := h [] X hX

theorem p3dm_future_step (R : R185Region) (F G : R181ResponseExpr → TreeR QStar)
    (h : p3dmFutureEqual R F G) (a : OmegaHaarAnchorIndex) :
    p3dmFutureEqual R (fun X => F (cnnaPrimitivePullback a X))
      (fun X => G (cnnaPrimitivePullback a X)) :=
  fun w X hX => h (a :: w) X hX

theorem p3dm_future_largest (R : R185Region)
    (rel : (R181ResponseExpr → TreeR QStar) → (R181ResponseExpr → TreeR QStar) → Prop)
    (now : ∀ F G, rel F G → ∀ X, r185RegionExpr R X → F X = G X)
    (step : ∀ F G, rel F G → ∀ a,
      rel (fun X => F (cnnaPrimitivePullback a X)) (fun X => G (cnnaPrimitivePullback a X)))
    (F G : R181ResponseExpr → TreeR QStar) (h : rel F G) :
    p3dmFutureEqual R F G := by
  intro w
  induction w generalizing F G with
  | nil => exact fun X hX => now F G h X hX
  | cons a w ih =>
    intro X hX
    exact ih _ _ (step F G h a) X hX

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "ev" => r181ResponseEval g
local notation "st" => r185VectorState g
local notation "cls" => r181AlgebraClass g

theorem p3dm_pullback_state (a : OmegaHaarAnchorIndex) (X : R181ResponseExpr) (u : H) :
    st u (cls (cnnaPrimitivePullback a X)) =
      st (omegaHaarCompletion_reflection g a u) (cls X) := by
  change B u (ev (r186ReflectionExpr a) (ev X (ev (r186ReflectionExpr a) u))) =
    B (omegaHaarCompletion_reflection g a u) (ev X (omegaHaarCompletion_reflection g a u))
  rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,← omegaHaarCompletion_reflection_selfAdjoint]

theorem p3dm_fixed_pair (C : R181ResponseExpr) (v : H)
    (hC : ∀ x y : H, B (ev C x) (ev C y) = B x y)
    (hv : ev C v = v) (u : H) :
    B v (ev C u) = B v u := by
  calc
    _ = B (ev C v) (ev C u) := congrArg (fun x => B x (ev C u)) hv.symm
    _ = _ := hC v u

theorem p3dm_fixed_rank_commute (C X : R181ResponseExpr) (v : H) (k : TreeR QStar)
    (hC : ∀ x y : H, B (ev C x) (ev C y) = B x y)
    (hv : ev C v = v)
    (hX : ∀ u : H, ev X u = S (k * B v u) v) (u : H) :
    ev X (ev C u) = ev C (ev X u) := by
  rw [hX (ev C u),hX u,p3dm_fixed_pair g C v hC hv u,r181ResponseEval_scale,hv]

theorem p3dm_fixed_orthogonal (C : R181ResponseExpr) (v u : H)
    (hC : ∀ x y : H, B (ev C x) (ev C y) = B x y)
    (hv : ev C v = v) (hu : B v u = 𝟘) :
    B v (ev C u) = 𝟘 :=
  (p3dm_fixed_pair g C v hC hv u).trans hu

theorem p3dm_reflection_split (a : OmegaHaarAnchorIndex) (u : H) :
    omegaHaarCompletion_reflection g a u =
      omegaHaarCompletion_add g (omegaHaarCompletion_reminimize g a u)
        (omegaHaarCompletion_neg g (omegaHaarCompletion_residual g a u)) := by
  apply omegaHaarCompletion_pair_ext g
  intro z
  rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_right]
  unfold omegaHaarCompletion_residual
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,neg_add,neg_neg]
  unfold omegaRealTwo
  rw [right_distrib,one_mul,add_assoc]
  exact congrArg (fun r => B z (omegaHaarCompletion_reminimize g a u) + r)
    (add_comm _ _)

theorem p3dm_phase_flip_average (a : OmegaHaarAnchorIndex)
    (u : H) (X : R181ResponseAlgebra g) :
    st u X + st (omegaHaarCompletion_reflection g a u) X =
      (st (omegaHaarCompletion_reminimize g a u) X +
        st (omegaHaarCompletion_residual g a u) X) +
      (st (omegaHaarCompletion_reminimize g a u) X +
        st (omegaHaarCompletion_residual g a u) X) := by
  have h := cnna113_hadamard_mixture g (omegaHaarCompletion_reminimize g a u)
    (omegaHaarCompletion_residual g a u) 𝟙 X
  simp only [cnna113CoherentRead,cnna113MixtureRead,one_mul,
    omegaHaarCompletion_residual_decompose,← p3dm_reflection_split] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dmPullWord
#print axioms LocalStar.Rootless.p3dmFutureEqual
#print axioms LocalStar.Rootless.p3dm_future_refl
#print axioms LocalStar.Rootless.p3dm_future_symm
#print axioms LocalStar.Rootless.p3dm_future_trans
#print axioms LocalStar.Rootless.p3dm_future_now
#print axioms LocalStar.Rootless.p3dm_future_step
#print axioms LocalStar.Rootless.p3dm_future_largest
#print axioms LocalStar.Rootless.p3dm_pullback_state
#print axioms LocalStar.Rootless.p3dm_fixed_pair
#print axioms LocalStar.Rootless.p3dm_fixed_rank_commute
#print axioms LocalStar.Rootless.p3dm_fixed_orthogonal
#print axioms LocalStar.Rootless.p3dm_reflection_split
#print axioms LocalStar.Rootless.p3dm_phase_flip_average
