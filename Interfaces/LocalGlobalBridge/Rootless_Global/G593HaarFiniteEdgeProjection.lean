import Rootless_Global.G592HaarEdgeCoordinatePair
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G0j45EdgewiseLimitUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r164EdgeCoord (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  omegaHaarCompletion_pair p U (r163EdgeUnit p e)

theorem r164EdgeCoord_drop (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeCoord p U e = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p U).potential e :=
  r163EdgeUnit_pair p U e

def r164EdgeSum (p : OmegaNode TreeN.zero) : List (OmegaOrientedEdge TreeN.zero) → ((OmegaOrientedEdge TreeN.zero) → TreeR QStar) → OmegaHaarNamedEnergyCompletion p
  | [], _ => omegaHaarCompletion_zero p
  | e::F, a => omegaHaarCompletion_add p (omegaHaarCompletion_scale p (a e) (r163EdgeUnit p e)) (r164EdgeSum p F a)

theorem r164EdgeSum_pair_right (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (a : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p U (r164EdgeSum p F a) = SComplex.sumRL F (fun e => a e * r164EdgeCoord p U e) := by
  induction F with
  | nil => exact omegaHaarCompletion_pair_zero_right p U
  | cons e F ih =>
    change omegaHaarCompletion_pair p U (omegaHaarCompletion_add p (omegaHaarCompletion_scale p (a e) (r163EdgeUnit p e)) (r164EdgeSum p F a)) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ih] <;> rfl

theorem r164EdgeSum_coord (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (a : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeCoord p (r164EdgeSum p F a) e = TreeR.ofQ (ind (memB e F)) * a e := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm,r164EdgeSum_pair_right]
  calc
    _ = SComplex.sumRL F (fun f => TreeR.ofQ (pt e f) * a f) := by
      apply SComplex.sumRL_congr
      intro f _
      unfold r164EdgeCoord
      by_cases h : e = f
      · subst f
        rw [r163EdgeUnit_pair_self,pt_self,TreeR.ofQ_one,mul_one,one_mul]
      · rw [r163EdgeUnit_pair_distinct p e f (fun he => h he.symm),pt_ne (fun he => h he.symm),TreeR.ofQ_zero,mul_zero,zero_mul]
    _ = _ := SComplex.sumRL_pt hF e a

theorem r164EdgeSum_coord_in (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (a : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    r164EdgeCoord p (r164EdgeSum p F a) e = a e := by
  rw [r164EdgeSum_coord p F hF,memB_true he,ind_true,TreeR.ofQ_one,one_mul]

theorem r164EdgeSum_coord_out (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (a : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    r164EdgeCoord p (r164EdgeSum p F a) e = 𝟘 := by
  rw [r164EdgeSum_coord p F hF,memB_false he,ind_false,TreeR.ofQ_zero,zero_mul]

theorem r164EdgeSum_congr (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (a b : (OmegaOrientedEdge TreeN.zero) → TreeR QStar)
    (h : ∀ e, InL e F → a e = b e) : r164EdgeSum p F a = r164EdgeSum p F b := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [r164EdgeSum_pair_right,r164EdgeSum_pair_right]
  exact SComplex.sumRL_congr F (fun e he => congrArg (fun t => t * r164EdgeCoord p C e) (h e he))

def r164EdgeProjection (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  r164EdgeSum p F (r164EdgeCoord p U)

theorem r164EdgeProjection_idem (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (U : OmegaHaarNamedEnergyCompletion p) :
    r164EdgeProjection p F (r164EdgeProjection p F U) = r164EdgeProjection p F U := by
  unfold r164EdgeProjection
  apply r164EdgeSum_congr
  intro e he
  exact r164EdgeSum_coord_in p F hF _ e he

theorem r164EdgeProjection_selfAdjoint (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164EdgeProjection p F U) V = omegaHaarCompletion_pair p U (r164EdgeProjection p F V) := by
  unfold r164EdgeProjection
  rw [omegaHaarCompletion_pair_comm p (r164EdgeSum p F (r164EdgeCoord p U)) V,r164EdgeSum_pair_right,r164EdgeSum_pair_right]
  exact SComplex.sumRL_congr F (fun e _ => mul_comm _ _)

theorem r164EdgeCoord_ext (p : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ e, r164EdgeCoord p U e = r164EdgeCoord p V e) : U = V := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  exact (r164EdgeCoord_drop p U e).symm.trans ((h e).trans (r164EdgeCoord_drop p V e))

theorem r164EdgeProjection_fixed_iff (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaHaarNamedEnergyCompletion p) :
    r164EdgeProjection p F U = U ↔ ∀ e, ¬ InL e F → r164EdgeCoord p U e = 𝟘 := by
  constructor
  · intro h e he
    rw [← h]
    exact r164EdgeSum_coord_out p F hF _ e he
  · intro h
    apply r164EdgeCoord_ext p
    intro e
    cases he : memB e F with
    | true => exact r164EdgeSum_coord_in p F hF _ e ((memB_iff e F).mp he)
    | false =>
      have hn := (memB_false_iff e F).mp he
      exact (r164EdgeSum_coord_out p F hF _ e hn).trans (h e hn).symm

end Rootless
end LocalStar
