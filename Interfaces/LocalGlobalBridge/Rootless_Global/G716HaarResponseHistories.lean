import Rootless_Global.G715HaarRegionalDualityObstruction
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G703HaarSectorResidualProjection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r186ReflectionExpr (a : OmegaHaarAnchorIndex) : R181ResponseExpr :=
  .sum (.scale omegaRealTwo (.sector a)) (.scale (-𝟙) .unit)

theorem r186ReflectionExpr_eval (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p) :
    r181ResponseEval p (r186ReflectionExpr a) U = omegaHaarCompletion_reflection p a U := by
  change omegaHaarCompletion_add p (omegaHaarCompletion_scale p omegaRealTwo (omegaHaarCompletion_reminimize p a U)) (omegaHaarCompletion_scale p (-𝟙) U) = _
  rw [r184Scale_minusOne] <;> rfl

theorem r186ReflectionExpr_local (R : R185Region) (a : OmegaHaarAnchorIndex) (h : R a) :
    r185RegionExpr R (r186ReflectionExpr a) := ⟨h,trivial⟩

def r186HistoryExpr : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex) → R181ResponseExpr
  | [] => .unit
  | x::L => .product (.product (r186ReflectionExpr x.1) (r186ReflectionExpr x.2)) (r186HistoryExpr L)

def r186HistoryAllowed (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) : Prop :=
  ∀ x, InL x L → R x.1 ∧ R x.2

theorem r186HistoryExpr_local (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) : r185RegionExpr R (r186HistoryExpr L) := by
  induction L with
  | nil => trivial
  | cons x L ih =>
    have hx := h x (Or.inl rfl)
    exact ⟨⟨r186ReflectionExpr_local R x.1 hx.1,r186ReflectionExpr_local R x.2 hx.2⟩,ih (fun y hy => h y (Or.inr hy))⟩

theorem r186History_pair (p : OmegaNode TreeN.zero) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r181ResponseEval p (r186HistoryExpr L) U) (r181ResponseEval p (r186HistoryExpr L) V) = omegaHaarCompletion_pair p U V := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change omegaHaarCompletion_pair p
      (r181ResponseEval p (r186ReflectionExpr x.1) (r181ResponseEval p (r186ReflectionExpr x.2) (r181ResponseEval p (r186HistoryExpr L) U)))
      (r181ResponseEval p (r186ReflectionExpr x.1) (r181ResponseEval p (r186ReflectionExpr x.2) (r181ResponseEval p (r186HistoryExpr L) V))) = _
    simp only [r186ReflectionExpr_eval,omegaHaarCompletion_reflection_pair,ih]

theorem r186History_energy (p : OmegaNode TreeN.zero) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (r181ResponseEval p (r186HistoryExpr L) U) = omegaHaarCompletion_energy p U := by
  rw [← omegaHaarCompletion_pair_self p _,← omegaHaarCompletion_pair_self p U,r186History_pair]

theorem r186History_star_left (p : OmegaNode TreeN.zero) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (U : OmegaHaarNamedEnergyCompletion p) :
    r181ResponseEval p (r181ResponseStar (r186HistoryExpr L)) (r181ResponseEval p (r186HistoryExpr L) U) = U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← r181ResponseStar_pair p (r186HistoryExpr L) C _,r186History_pair]

theorem r186Reflection_omitted (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p) :
    omegaHaarCompletion_reflection p a U = omegaHaarCompletion_neg p U := by
  unfold omegaHaarCompletion_reflection
  rw [h,omegaHaarCompletion_scale_zeroVector]
  exact omegaHaarCompletion_zero_add p _

theorem r186Step_commonKernel_fixed (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p)
    (ha : omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p)
    (hd : omegaHaarCompletion_reminimize p d U = omegaHaarCompletion_zero p) :
    omegaHaarCompletion_responseStep p a d U = U := by
  unfold omegaHaarCompletion_responseStep
  rw [r186Reflection_omitted p d U hd]
  have hn : omegaHaarCompletion_reminimize p a (omegaHaarCompletion_neg p U) = omegaHaarCompletion_zero p := by
    rw [omegaHaarCompletion_reminimize_neg,ha]
    apply omegaHaarCompletion_pair_ext p
    intro C
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  rw [r186Reflection_omitted p a _ hn]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem r186History_commonKernel_fixed (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (U : OmegaHaarNamedEnergyCompletion p)
    (hz : ∀ a, R a → omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p) :
    r181ResponseEval p (r186HistoryExpr L) U = U := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change r181ResponseEval p (r186ReflectionExpr x.1) (r181ResponseEval p (r186ReflectionExpr x.2) (r181ResponseEval p (r186HistoryExpr L) U)) = _
    rw [ih (fun y hy => h y (Or.inr hy)),r186ReflectionExpr_eval,r186ReflectionExpr_eval]
    exact r186Step_commonKernel_fixed p x.1 x.2 U (hz _ (h x (Or.inl rfl)).1) (hz _ (h x (Or.inl rfl)).2)

end Rootless
end LocalStar
