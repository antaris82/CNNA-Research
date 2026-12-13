import Phase3_0011.GlobalMatrixUnits
import Rootless_Global.G709HaarRankFamilyCommutant

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN)
local notation "V" => R174Vector o
local notation "C" => Child (r248Arity b)
local notation "η" => r249Eta o b
local notation "v" => r249Eval o b
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "Z" => omegaHaarCompletion_zero o

theorem p3cw_eta_root (c : C) : η [c] = v [] c := by
  rw [r249_eta_cons]
  change omegaHaarCompletion_add o (S (TreeR.ofQ (inv (r249P b))) Z) (v [] c) = _
  rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem p3cw_eta_parent_pair (c : C) (w : R248Word b) :
    E (η (c::w)) (η w) = TreeR.ofQ (inv (r249P b)*r249NormSq b (Word.depth w)) := by
  have hz : E (η w) (v w c) = 𝟘 :=
    r249_eta_pair_off o b w w _ (r249_amp_balanced b c) (r249_not_self_anc b w)
  rw [r249_eta_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_comm o (v w c) (η w),hz,add_zero,r249_eta_norm,← TreeR.ofQ_mul]

theorem p3cw_eta_parent_overlap (c d : C) (w : R248Word b) : E (η (c::d::w)) (η (d::w)) ≠ 𝟘 := by
  rw [p3cw_eta_parent_pair]
  intro h
  have he := TreeR.ofQ_injective (h.trans TreeR.ofQ_zero.symm)
  exact TField.mul_ne_zero' (TOField.inv_ne_zero (omegaNoteArity_ne_zero (TreeN.succ b)))
    (LocalStar.ne_zero_of_pos (r249C_norm_pos b d w)) he

theorem p3cw_eta_root_pair (c d : C) : E (η [c]) (η [d]) = TreeR.ofQ (r249Amplitude b c d.idx) := by
  rw [p3cw_eta_root,p3cw_eta_root]
  exact r249_eval_pair o b [] d (r249Amplitude b c) (r249_amp_balanced b c)

theorem p3cw_eta_root_overlap (c d : C) : E (η [c]) (η [d]) ≠ 𝟘 := by
  rw [p3cw_eta_root_pair]
  intro h
  have he := TreeR.ofQ_injective (h.trans TreeR.ofQ_zero.symm)
  cases Child.decEq d c with
  | isTrue hc =>
    rw [hc,r249_amp_selected] at he
    exact TField.zero_ne_one he.symm
  | isFalse hc =>
    rw [r249_amp_other b c d hc] at he
    have hh := congrArg (fun x : QStar => -x) he
    rw [neg_neg,neg_zero] at hh
    exact TOField.inv_ne_zero (TField.natCast_succ_ne_zero (K := QStar) b) hh

theorem p3cw_eta_orthogonal_eval (R : V) (h : ∀ c w, E R (η (c::w)) = 𝟘) (c : C) (w : R248Word b) : E R (v w c) = 𝟘 := by
  have hw : E R (η w) = 𝟘 := by
    cases w with
    | nil => exact omegaHaarCompletion_pair_zero_right o R
    | cons d w => exact h d w
  have hc := h c w
  rw [r249_eta_cons,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hw,mul_zero,zero_add] at hc
  exact hc

theorem p3cw_eta_rank_normalized (c : C) (w : R248Word b) : r249CK b (c::w) * E (η (c::w)) (η (c::w)) = 𝟙 := by
  rw [r249_eta_norm]
  exact r249C_kappa b c w

theorem p3cw_eta_rank_actual (c : C) (w : R248Word b) (R : V) :
    r181ResponseEval o (p3kAncestorRankExpr o b c w) R = S (r249CK b (c::w)*E (η (c::w)) R) (η (c::w)) := by
  rw [p3k_eval_ancestor_rank,omegaHaarCompletion_pair_comm o R]

variable (T : R165Endo o) (hT : R181SectorCommutant o T)
variable (ha : ∀ U U', T (omegaHaarCompletion_add o U U') = omegaHaarCompletion_add o (T U) (T U'))
variable (hs : ∀ r U, T (omegaHaarCompletion_scale o r U) = omegaHaarCompletion_scale o r (T U))

abbrev p3cwEtaScalar (c : C) (w : R248Word b) :=
  r185RankFamilyScalar o T (η (c::w)) (r249CK b (c::w))
include hT ha hs in
theorem p3cw_eta_eigen (c : C) (w : R248Word b) : T (η (c::w)) = S (p3cwEtaScalar o b T c w) (η (c::w)) :=
  r185RankFamily_eigen o T hT ha hs (p3kAncestorRankExpr o b c w) _ _
    (p3cw_eta_rank_normalized o b c w) (p3cw_eta_rank_actual o b c w)
include hT ha hs in
theorem p3cw_eta_coord (c : C) (w : R248Word b) (R : V) : E (η (c::w)) (T R) = p3cwEtaScalar o b T c w * E (η (c::w)) R :=
  r185RankFamily_coord o T hT ha hs (p3kAncestorRankExpr o b c w) _ R _
    (p3cw_eta_rank_normalized o b c w) (p3cw_eta_rank_actual o b c w)
include hT ha hs in
theorem p3cw_eta_scalar_constant (d c : C) (w : R248Word b) : p3cwEtaScalar o b T c w = p3cwEtaScalar o b T d [] := by
  induction w generalizing c with
  | nil =>
    exact r185RankFamily_overlap o T _ _ _ _ (p3cw_eta_coord o b T hT ha hs c [])
      (p3cw_eta_eigen o b T hT ha hs d []) (p3cw_eta_root_overlap o b c d)
  | cons e w ih =>
    have he : p3cwEtaScalar o b T c (e::w) = p3cwEtaScalar o b T e w :=
      r185RankFamily_overlap o T _ _ _ _ (p3cw_eta_coord o b T hT ha hs c (e::w))
        (p3cw_eta_eigen o b T hT ha hs e w) (p3cw_eta_parent_overlap o b c e w)
    exact he.trans (ih e)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cw_eta_root
#print axioms LocalStar.Rootless.p3cw_eta_parent_pair
#print axioms LocalStar.Rootless.p3cw_eta_parent_overlap
#print axioms LocalStar.Rootless.p3cw_eta_root_pair
#print axioms LocalStar.Rootless.p3cw_eta_root_overlap
#print axioms LocalStar.Rootless.p3cw_eta_orthogonal_eval
#print axioms LocalStar.Rootless.p3cw_eta_rank_normalized
#print axioms LocalStar.Rootless.p3cw_eta_rank_actual

#print axioms LocalStar.Rootless.p3cwEtaScalar
#print axioms LocalStar.Rootless.p3cw_eta_eigen
#print axioms LocalStar.Rootless.p3cw_eta_coord
#print axioms LocalStar.Rootless.p3cw_eta_scalar_constant
