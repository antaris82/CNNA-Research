import Phase3_0100.RankBlockSpan
import Rootless_Global.G718HaarUnrestrictedFixedVectors
import Rootless_Global.G697HaarResponseCovariantAlgebra
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => R174Vector p
local notation "E" => omegaHaarCompletion_pair p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "S" => omegaHaarCompletion_scale p
local notation "Z" => omegaHaarCompletion_zero p

def p3cxEtaAt (a : OmegaHaarAnchorIndex) (w : R248Word a.b) : H :=
  omegaHaarCompletion_rebase a.root p (r249Eta a.root a.b w)

theorem p3cx_eta_at_pair (a : OmegaHaarAnchorIndex) (u v : R248Word a.b) :
    E (p3cxEtaAt p a u) (p3cxEtaAt p a v) = omegaHaarCompletion_pair a.root (r249Eta a.root a.b u) (r249Eta a.root a.b v) :=
  r252_rebase_pair a.root p _ _

theorem p3cx_eta_at_fixed (a : OmegaHaarAnchorIndex) (w : R248Word a.b) : P a (p3cxEtaAt p a w) = p3cxEtaAt p a w := by
  unfold p3cxEtaAt
  rw [← omegaHaarCompletion_reminimize_rebase,r249_eta_fixed]

theorem p3cx_eta_at_root_unit (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) : E (p3cxEtaAt p a [c]) (p3cxEtaAt p a [c]) = 𝟙 := by
  rw [p3cx_eta_at_pair,p3cw_eta_root,r249_eval_unit]

theorem p3cx_eta_at_total (a : OmegaHaarAnchorIndex) (U : H) (hf : P a U = U)
    (h : ∀ (c : Child (r248Arity a.b)) (w : R248Word a.b), E U (p3cxEtaAt p a (c::w)) = 𝟘) : U = Z := by
  let X := omegaHaarCompletion_rebase p a.root U
  have hx : omegaHaarCompletion_reminimize a.root a X = X := by
    change omegaHaarCompletion_reminimize a.root a (omegaHaarCompletion_rebase p a.root U) = _
    rw [← omegaHaarCompletion_reminimize_rebase,hf]
  have he (c : Child (r248Arity a.b)) (w : R248Word a.b) :
      omegaHaarCompletion_pair a.root X (r249Eta a.root a.b (c::w)) = 𝟘 := by
    have hp := r252_rebase_pair p a.root U (p3cxEtaAt p a (c::w))
    unfold p3cxEtaAt at hp
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id] at hp
    exact hp.trans (h c w)
  have hz := p3cx_eta_total_in_cone a.root a.b X hx he
  have hh := congrArg (omegaHaarCompletion_rebase a.root p) hz
  change omegaHaarCompletion_rebase a.root p (omegaHaarCompletion_rebase p a.root U) = _ at hh
  rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,r252_rebase_zero] at hh
  exact hh

theorem p3cx_eta_at_rank_normalized (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) :
    r249CK a.b (c::w)*E (p3cxEtaAt p a (c::w)) (p3cxEtaAt p a (c::w)) = 𝟙 := by
  rw [p3cx_eta_at_pair]
  exact p3cw_eta_rank_normalized a.root a.b c w

theorem p3cx_eta_at_rank_actual (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) (U : H) :
    r181ResponseEval p (p3kAncestorRankExpr a.root a.b c w) U = S (r249CK a.b (c::w)*E (p3cxEtaAt p a (c::w)) U) (p3cxEtaAt p a (c::w)) := by
  let X := omegaHaarCompletion_rebase p a.root U
  have hu : omegaHaarCompletion_rebase a.root p X = U :=
    (omegaHaarCompletion_rebase_comp p a.root p U).trans (omegaHaarCompletion_rebase_id p U)
  have hh := congrArg (omegaHaarCompletion_rebase a.root p) (p3cw_eta_rank_actual a.root a.b c w X)
  rw [r182ResponseEval_rebase,hu,omegaHaarCompletion_rebase_scale] at hh
  have hp := r252_rebase_pair a.root p (r249Eta a.root a.b (c::w)) X
  rw [hu] at hp
  rw [← hp] at hh
  exact hh

variable (T : R165Endo p) (hT : R181SectorCommutant p T)
variable (ha : ∀ U U', T (omegaHaarCompletion_add p U U') = omegaHaarCompletion_add p (T U) (T U'))
variable (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))

abbrev p3cxEtaAtScalar (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) :=
  r185RankFamilyScalar p T (p3cxEtaAt p a (c::w)) (r249CK a.b (c::w))

include hT ha hs in
theorem p3cx_eta_at_eigen (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) :
    T (p3cxEtaAt p a (c::w)) = S (p3cxEtaAtScalar p T a c w) (p3cxEtaAt p a (c::w)) :=
  r185RankFamily_eigen p T hT ha hs (p3kAncestorRankExpr a.root a.b c w) _ _
    (p3cx_eta_at_rank_normalized p a c w) (p3cx_eta_at_rank_actual p a c w)

include hT ha hs in
theorem p3cx_eta_at_coord (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) (U : H) :
    E (p3cxEtaAt p a (c::w)) (T U) = p3cxEtaAtScalar p T a c w * E (p3cxEtaAt p a (c::w)) U :=
  r185RankFamily_coord p T hT ha hs (p3kAncestorRankExpr a.root a.b c w) _ U _
    (p3cx_eta_at_rank_normalized p a c w) (p3cx_eta_at_rank_actual p a c w)

include hT ha hs in
theorem p3cx_eta_at_scalar_constant (a : OmegaHaarAnchorIndex) (d c : Child (r248Arity a.b)) (w : R248Word a.b) :
    p3cxEtaAtScalar p T a c w = p3cxEtaAtScalar p T a d [] := by
  induction w generalizing c with
  | nil =>
    apply r185RankFamily_overlap p T _ _ _ _ (p3cx_eta_at_coord p T hT ha hs a c []) (p3cx_eta_at_eigen p T hT ha hs a d [])
    rw [p3cx_eta_at_pair]
    exact p3cw_eta_root_overlap a.root a.b c d
  | cons e w ih =>
    have he : p3cxEtaAtScalar p T a c (e::w) = p3cxEtaAtScalar p T a e w := by
      apply r185RankFamily_overlap p T _ _ _ _ (p3cx_eta_at_coord p T hT ha hs a c (e::w)) (p3cx_eta_at_eigen p T hT ha hs a e w)
      rw [p3cx_eta_at_pair]
      exact p3cw_eta_parent_overlap a.root a.b c e w
    exact he.trans (ih e)

def p3cxAnchorScalar (a : OmegaHaarAnchorIndex) : TreeR QStar :=
  p3cxEtaAtScalar p T a (Child.first (TreeN.zero_lt_succ _)) []

include hT ha hs in
theorem p3cx_anchor_scalar_action (a : OmegaHaarAnchorIndex) (U : H) (hf : P a U = U) :
    T U = S (p3cxAnchorScalar p T a) U := by
  let R := omegaHaarCompletion_difference p (T U) (S (p3cxAnchorScalar p T a) U)
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  change R = Z
  apply p3cx_eta_at_total p a R
  · change P a (omegaHaarCompletion_difference p (T U) (S (p3cxAnchorScalar p T a) U)) = R
    rw [omegaHaarCompletion_reminimize_difference,← hT a U,hf,omegaHaarCompletion_reminimize_scale,hf]
  · intro c w
    rw [omegaHaarCompletion_pair_comm p R,show R = omegaHaarCompletion_difference p (T U) (S (p3cxAnchorScalar p T a) U) from rfl,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,p3cx_eta_at_coord p T hT ha hs a c w]
    rw [p3cx_eta_at_scalar_constant p T hT ha hs a (Child.first (TreeN.zero_lt_succ _)) c w]
    exact add_neg_cancel _

include hT ha hs in
theorem p3cx_anchor_scalar_nested (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) :
    p3cxAnchorScalar p T a = p3cxAnchorScalar p T d := by
  let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
  let U := p3cxEtaAt p a [c]
  have hu : P a U = U := p3cx_eta_at_fixed p a [c]
  have hd : P d U = U := by
    calc
      _ = P d (P a U) := congrArg (P d) hu.symm
      _ = P a U := omegaHaarCompletion_reminimize_nested_up p a d h U
      _ = U := hu
  have he := (p3cx_anchor_scalar_action p T hT ha hs a U hu).symm.trans (p3cx_anchor_scalar_action p T hT ha hs d U hd)
  have hh := congrArg (E U) he
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,show E U U = 𝟙 from p3cx_eta_at_root_unit p a c,mul_one,mul_one] at hh
  exact hh

include hT ha hs in
theorem p3cx_anchor_scalar_common (a d : OmegaHaarAnchorIndex) : p3cxAnchorScalar p T a = p3cxAnchorScalar p T d := by
  obtain ⟨s,ha',hd'⟩ := omegaHaarAnchorLE_common a d
  exact (p3cx_anchor_scalar_nested p T hT ha hs a s ha').trans (p3cx_anchor_scalar_nested p T hT ha hs d s hd').symm

include hT ha hs in
theorem p3cx_global_real_commutant_scalar (U : H) : T U = S (p3cxAnchorScalar p T ⟨p,TreeN.zero⟩) U := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply r186AllProjectors_zero p
  intro a
  rw [omegaHaarCompletion_reminimize_difference,← hT a U,omegaHaarCompletion_reminimize_scale,
    p3cx_anchor_scalar_action p T hT ha hs a (P a U) (omegaHaarCompletion_reminimize_idem p a U),
    p3cx_anchor_scalar_common p T hT ha hs a ⟨p,TreeN.zero⟩]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cxEtaAt
#print axioms LocalStar.Rootless.p3cx_eta_at_pair
#print axioms LocalStar.Rootless.p3cx_eta_at_fixed
#print axioms LocalStar.Rootless.p3cx_eta_at_root_unit
#print axioms LocalStar.Rootless.p3cx_eta_at_total
#print axioms LocalStar.Rootless.p3cx_eta_at_rank_normalized
#print axioms LocalStar.Rootless.p3cx_eta_at_rank_actual
#print axioms LocalStar.Rootless.p3cxEtaAtScalar
#print axioms LocalStar.Rootless.p3cx_eta_at_eigen
#print axioms LocalStar.Rootless.p3cx_eta_at_coord
#print axioms LocalStar.Rootless.p3cx_eta_at_scalar_constant
#print axioms LocalStar.Rootless.p3cxAnchorScalar
#print axioms LocalStar.Rootless.p3cx_anchor_scalar_action
#print axioms LocalStar.Rootless.p3cx_anchor_scalar_nested
#print axioms LocalStar.Rootless.p3cx_anchor_scalar_common
#print axioms LocalStar.Rootless.p3cx_global_real_commutant_scalar
