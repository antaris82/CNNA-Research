import Phase3_0154.ExteriorCrossTransfer
import Phase3_0154.ExteriorMixedProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "F" => omegaHaarCompletion_rebase
local notation "V" => omegaSelectedWordNode TreeN.zero

theorem ff_cross_rebase_descendant (o : N) (b d f : TreeN) (hd : TreeN.PathLE b d)
    (w t : R248Word b) :
    r249Deep (V o w) d f (r248WordIncl b d hd t) = r249Deep o b f (appL t w) := by
    apply congrArg (fun u => OmegaHaarAnchorIndex.mk u f)
    change omegaDescend TreeN.zero (V o w)
      (ArityEmbedding.wordOmega (r248WordIncl b d hd t)) = _
    rw [r248C_wordOmega_incl]
    exact (omegaSelectedWordNode_appL TreeN.zero o t w).symm

def ffCrossAmplitude (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w t : R248Word b) : TreeR QStar :=
    B (V o w) (r249Eta (V o w) d (r248WordIncl b d hd t))
        (F o (V o w) (r249Profile o b d hd w))

theorem ff_cross_project_descendant (o : N) (b d f : TreeN) (hd : TreeN.PathLE b d)
    (hf : TreeN.PathLE d f) (w t : R248Word b) (c : Child (r248Arity b)) :
    let a := V o (c::w)
    let pr := r249Profile o b d hd (c::w)
    P o (r249Deep o b f (appL t (c::w))) pr =
      A o (S o (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)))
          (r249Profile o b d hd (appL t (c::w))))
        (S o (ffCrossAmplitude o b d hd (c::w) t)
          (F a o (r249Profile a d f hf (r248WordIncl b d hd t)))) := by
    intro a pr
    let u := r248WordIncl b d hd t
    let x := F o a pr
    have hfix : P a (r249Base a d) x = x := by
        change P a (r249Deep o b d (c::w)) (F o a pr) = F o a pr
        rw [← omegaHaarCompletion_reminimize_rebase,r249_profile_fixed]
    have h := ff_cross_project_on_base a d f hf u x hfix
    have ht := congrArg (F a o) h
    change F a o (P a (r249Deep a d f u) (F o a pr)) =
        F a o (A a (P a (r249Deep a d d u) (F o a pr))
          (S a (ffCrossAmplitude o b d hd (c::w) t) (r249Profile a d f hf u))) at ht
    rw [omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_rebase_comp,
        omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_add,
        omegaHaarCompletion_rebase_scale,omegaHaarCompletion_reminimize_rebase,
        omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
        ff_cross_rebase_descendant o b d f hd (c::w) t,
        ff_cross_rebase_descendant o b d d hd (c::w) t,
        ff_mixed_profile_project_descendant o b d d hd hd (TreeN.le_refl _) w t c] at ht
    exact ht

theorem ff_cross_marker_projection (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x : OmegaHaarNamedEnergyCompletion o) (hx : P o (r249Base o b) x = x) :
    r.read o (P o (r249Deep o b r.partner r.word) x) = B o (r249Eta o b r.word) x := by
    have hc : P o (r249Base o b) (P o (r249Deep o b b r.word) x) =
        P o (r249Deep o b b r.word) x :=
            omegaHaarCompletion_reminimize_nested_up o _ _
                (ff_cross_same_arity_subanchor o b r.word) x
    have h := ff_cross_project_on_base o b r.partner (TreeN.le_of_lt r.bigger) r.word x hx
    change P o (r249Deep o b r.partner r.word) x =
        A o (P o (r249Deep o b b r.word) x) (S o (B o (r249Eta o b r.word) x) (r.profile o)) at h
    rw [h,ff_mixed_read_add,ff_mixed_read_base o r _ hc,ff_mixed_read_scale,
        ff_mixed_read_own,mul_one,zero_add]

theorem ff_cross_marker_reflection (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x : OmegaHaarNamedEnergyCompletion o) (hx : P o (r249Base o b) x = x) :
    r.read o (omegaHaarCompletion_reflection o (r249Deep o b r.partner r.word) x) =
      omegaRealTwo * B o (r249Eta o b r.word) x := by
    rw [ff_mixed_read_reflection,ff_cross_marker_projection o r x hx,
        ff_mixed_read_base o r x hx,neg_zero,add_zero]

theorem ff_cross_voiced_iff (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x : OmegaHaarNamedEnergyCompletion o) (hx : P o (r249Base o b) x = x) :
    (P o (r249Deep o b r.partner r.word) x = P o (r249Deep o b b r.word) x) ↔
      B o (r249Eta o b r.word) x = 𝟘 := by
    constructor
    · intro h
      rw [← ff_cross_marker_projection o r x hx,h]
      exact ff_mixed_read_base o r _
          (omegaHaarCompletion_reminimize_nested_up o _ _
            (ff_cross_same_arity_subanchor o b r.word) x)
    · intro h
      rw [ff_cross_project_on_base o b r.partner (TreeN.le_of_lt r.bigger) r.word x hx,
          h,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem ff_cross_correction_range (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (x : OmegaHaarNamedEnergyCompletion o) (hx : P o (r249Base o b) x = x) :
    D o (P o (r249Deep o b r.partner r.word) x) (P o (r249Deep o b b r.word) x) =
        S o (B o (r249Eta o b r.word) x) (r.profile o) := by
    have h := ff_cross_project_on_base o b r.partner (TreeN.le_of_lt r.bigger) r.word x hx
    change P o (r249Deep o b r.partner r.word) x =
      A o (P o (r249Deep o b b r.word) x) (S o (B o (r249Eta o b r.word) x) (r.profile o)) at h
    rw [h]
    apply omegaHaarCompletion_pair_ext o
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_right_comm,add_neg_cancel,zero_add]

theorem ff_cross_correction_attains (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (a : TreeR QStar) :
    ∃ x, P o (r249Base o b) x = x ∧
        D o (P o (r249Deep o b r.partner r.word) x) (P o (r249Deep o b b r.word) x) =
            S o a (r.profile o) := by
    let x := S o (a*r249CK b r.word) (r249Eta o b r.word)
    have hx : P o (r249Base o b) x = x := by
        dsimp only [x]
        rw [omegaHaarCompletion_reminimize_scale,r249_eta_fixed]
    refine ⟨x,hx,?_⟩
    rw [ff_cross_correction_range o r x hx]
    have ha : B o (r249Eta o b r.word) x = a := by
        dsimp only [x]
        rw [omegaHaarCompletion_pair_scale_right,r249_eta_norm,mul_assoc]
        have hnorm : r249CK b r.word * TreeR.ofQ (r249NormSq b (Word.depth r.word)) = 𝟙 :=
            r249C_kappa b r.head r.tail
        rw [hnorm,mul_one]
    rw [ha]

theorem ff_cross_profile_nonzero (o : N) {b : TreeN} (r : FFMixedProfileRow b) :
    r.profile o ≠ omegaHaarCompletion_zero o := by
    intro h
    have z := ff_mixed_read_own o r
    rw [h,ff_mixed_read_base o r _ (omegaHaarCompletion_reminimize_zero o _)] at z
    exact TreeR.zero_ne_one z

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cross_rebase_descendant
#print axioms LocalStar.Rootless.ff_cross_project_descendant

#print axioms LocalStar.Rootless.ff_cross_marker_projection
#print axioms LocalStar.Rootless.ff_cross_marker_reflection
#print axioms LocalStar.Rootless.ff_cross_voiced_iff

#print axioms LocalStar.Rootless.ff_cross_correction_range
#print axioms LocalStar.Rootless.ff_cross_correction_attains
#print axioms LocalStar.Rootless.ff_cross_profile_nonzero
