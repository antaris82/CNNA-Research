import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G204HistoryDtNOrderObstruction
import Rootless_Global.G143OmegaFourChartZornGate

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r181ResponseHistory : List OmegaHaarAnchorIndex → R181ResponseExpr
  | [] => .unit
  | a::rest => .product (.sector a) (r181ResponseHistory rest)

def r181HistorySupport (H K : List OmegaHaarAnchorIndex) : Prop :=
  ∀ a, InL a H ↔ InL a K

theorem r181HistorySupport_swap (a b : OmegaHaarAnchorIndex) :
    r181HistorySupport [a,b] [b,a] := by
  intro c
  constructor
  · intro h
    cases h with
    | inl h => exact Or.inr (Or.inl h)
    | inr h =>
      cases h with
      | inl h => exact Or.inl h
      | inr h => exact False.elim h
  · intro h
    cases h with
    | inl h => exact Or.inr (Or.inl h)
    | inr h =>
      cases h with
      | inl h => exact Or.inl h
      | inr h => exact False.elim h

theorem r181History_two_adjoint (p : OmegaNode TreeN.zero) (a b : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r181ResponseEval p (r181ResponseHistory [a,b]) U) V =
      omegaHaarCompletion_pair p U (r181ResponseEval p (r181ResponseHistory [b,a]) V) := by
  change omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p b U)) V =
    omegaHaarCompletion_pair p U (omegaHaarCompletion_reminimize p b (omegaHaarCompletion_reminimize p a V))
  rw [omegaHaarCompletion_reminimize_selfAdjoint p a,omegaHaarCompletion_reminimize_selfAdjoint p b]

theorem r181History_sameSupport_distinct (p : OmegaNode TreeN.zero) :
    ∃ H K : List OmegaHaarAnchorIndex, r181HistorySupport H K ∧
      r181ResponseEval p (r181ResponseHistory H) ≠ r181ResponseEval p (r181ResponseHistory K) := by
  obtain ⟨a,b,U,h⟩ := omegaHaarCompletion_has_noncommuting_sectors p
  refine ⟨[a,b],[b,a],r181HistorySupport_swap a b,?_⟩
  intro he
  apply h
  unfold omegaHaarCompletion_commutator
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr (congrFun he U)

theorem r181History_not_support_factor (p : OmegaNode TreeN.zero) :
    ¬ ∃ read : List OmegaHaarAnchorIndex → R165Endo p,
      (∀ H K, r181HistorySupport H K → read H = read K) ∧
      (∀ H, read H = r181ResponseEval p (r181ResponseHistory H)) := by
  rintro ⟨read,hr,he⟩
  obtain ⟨H,K,hS,hN⟩ := r181History_sameSupport_distinct p
  apply hN
  exact (he H).symm.trans ((hr H K hS).trans (he K))

theorem r181History_Zorn_not_terminalFactor {i j : Child four} (hij : i ≠ j)
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero) (v : OmegaNode TreeN.zero) (label : Child four → TreeN)
    (U W : OmegaNode TreeN.zero → QStar) :
    (¬ ∃ read : (OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar) → COp four,
      read (omegaFiniteDtNMatrix anchor (d::c::vs) (Or.inr (Or.inr ha))) = histJ i j ∧
      read (omegaFiniteDtNMatrix anchor (c::d::vs) (Or.inr (Or.inr ha))) = histJ j i) ∧
    (omegaHistoryChartSkew v label j i U W = -omegaHistoryChartSkew v label i j U W) ∧
    Zorn.IsDerivation (Zorn.derivZ (Zorn.ttT (histJ i j))) ∧
    ¬ Zorn.IsDerivation (Zorn.blockZ (Zorn.histJ_skew i j)) :=
  ⟨omegaActiveHistory_not_DtN_histJ_factor hij anchor vs ha c d,
    omegaChosenFourChart_historicalZornGate v label hij U W⟩

end Rootless
end LocalStar
