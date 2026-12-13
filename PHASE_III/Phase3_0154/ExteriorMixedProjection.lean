import Phase3_0154.ExteriorMixedEdge
import Phase3_0108.ProfileGram

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale

theorem ff_mixed_deep_anchor_le (o : N) (b d f : TreeN) (hf : TreeN.PathLE b f)
    (hfd : TreeN.PathLE f d) (w t : R248Word b) :
    OmegaHaarAnchorLE (r249Deep o b f (appL t w)) (r249Deep o b d w) := by
    refine ⟨hfd, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨
        r248WordIncl b d (TreeN.le_trans hf hfd) t, ?_⟩⟩
    change omegaDescend TreeN.zero (omegaSelectedWordNode TreeN.zero o w)
      (ArityEmbedding.wordOmega (r248WordIncl b d (TreeN.le_trans hf hfd) t)) = _
    rw [r248C_wordOmega_incl]
    exact (omegaSelectedWordNode_appL TreeN.zero o t w).symm

theorem ff_mixed_profile_project_descendant (o : N) (b d f : TreeN)
    (hd : TreeN.PathLE b d) (hf : TreeN.PathLE b f) (hfd : TreeN.PathLE f d)
    (w t : R248Word b) (c : Child (r248Arity b)) :
    P o (r249Deep o b f (appL t (c::w))) (r249Profile o b d hd (c::w)) =
        S o (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)))
            (r249Profile o b f hf (appL t (c::w))) := by
    have hn := r249_Q_ancestor o b d hd [] c w (r249Amplitude b c) (r249_amp_balanced b c)
    change P o (r249Deep o b d (c::w)) (r249Eval o b w c) =
      S o (TreeR.ofQ (r249Coeff b (r249Amplitude b c) c [])) (r249Profile o b d hd (c::w)) at hn
    rw [r249_coeff_nil,r249_amp_selected,TreeR.ofQ_one,omegaHaarCompletion_scale_one] at hn
    have he := r249_Q_ancestor o b f hf t c w (r249Amplitude b c) (r249_amp_balanced b c)
    rw [appL_assoc] at he
    change P o (r249Deep o b f (appL t (c::w))) (r249Eval o b w c) =
      S o (TreeR.ofQ (r249Coeff b (r249Amplitude b c) c t))
        (r249Profile o b f hf (appL t (c::w))) at he
    unfold r249Coeff at he
    rw [r249_amp_selected,one_mul] at he
    rw [← hn,omegaHaarCompletion_reminimize_nested_down o _ _
        (ff_mixed_deep_anchor_le o b d f hf hfd (c::w) t)]
    exact he

theorem ff_mixed_profile_pair_descendant (o : N) (b d f : TreeN)
    (hd : TreeN.PathLE b d) (hf : TreeN.PathLE b f) (hfd : TreeN.PathLE f d)
    (w t : R248Word b) (c : Child (r248Arity b)) :
    omegaHaarCompletion_pair o (r249Profile o b d hd (c::w))
        (r249Profile o b f hf (appL t (c::w))) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) *
        TreeR.ofQ (r248CEnergy b f) := by
    calc
        _ = omegaHaarCompletion_pair o (r249Profile o b d hd (c::w))
            (P o (r249Deep o b f (appL t (c::w)))
                (r249Profile o b f hf (appL t (c::w)))) := by rw [r249_profile_fixed]
        _ = omegaHaarCompletion_pair o
            (P o (r249Deep o b f (appL t (c::w))) (r249Profile o b d hd (c::w)))
            (r249Profile o b f hf (appL t (c::w))) :=
                (omegaHaarCompletion_reminimize_selfAdjoint o _ _ _).symm
        _ = _ := by
            rw [ff_mixed_profile_project_descendant o b d f hd hf hfd,
                omegaHaarCompletion_pair_scale_left,r249_profile_self]

theorem ff_mixed_reflection_descendant (o : N) (b d f : TreeN)
    (hd : TreeN.PathLE b d) (hf : TreeN.PathLE b f) (hfd : TreeN.PathLE f d)
    (w t : R248Word b) (c : Child (r248Arity b)) :
    omegaHaarCompletion_reflection o (r249Deep o b f (appL t (c::w)))
        (r249Profile o b d hd (c::w)) =
      omegaHaarCompletion_difference o
        (S o omegaRealTwo (S o (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)))
          (r249Profile o b f hf (appL t (c::w)))))
        (r249Profile o b d hd (c::w)) := by
    rw [omegaHaarCompletion_reflection,ff_mixed_profile_project_descendant o b d f hd hf hfd]

theorem ff_mixed_descendant_ignores_prior_reflection (o : N) (b d f : TreeN)
    (hf : TreeN.PathLE b f) (hfd : TreeN.PathLE f d) (w t : R248Word b)
    (x : OmegaHaarNamedEnergyCompletion o) :
    P o (r249Deep o b f (appL t w))
        (omegaHaarCompletion_reflection o (r249Deep o b d w) x) =
      P o (r249Deep o b f (appL t w)) x := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_nested_down o _ _ (ff_mixed_deep_anchor_le o b d f hf hfd w t)]
    apply omegaHaarCompletion_pair_ext o
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem ff_mixed_read_reflection (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (q : OmegaHaarAnchorIndex) (x : OmegaHaarNamedEnergyCompletion o) :
    r.read o (omegaHaarCompletion_reflection o q x) =
        omegaRealTwo * r.read o (P o q x) + -r.read o x := by
    unfold FFMixedProfileRow.read ffReadExtra r164EdgeCoord
    rw [omegaHaarCompletion_reflection,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_scale_left,left_distrib,mul_left_comm]
    rw [mul_neg]

theorem ff_mixed_read_omitted_reflection (o : N) {b : TreeN} (r : FFMixedProfileRow b)
    (q : OmegaHaarAnchorIndex) (x : OmegaHaarNamedEnergyCompletion o)
    (hq : ∀ n, ¬ InL (ffExtraEdge o b r.word r.marker.idx)
        (omegaSectorEdgeCut TreeN.zero q.root (r248Arity q.b) n)) :
    r.read o (omegaHaarCompletion_reflection o q x) = -r.read o x := by
    have hz := ff_fixed_omitted_coord o q (P o q x)
        (omegaHaarCompletion_reminimize_idem o q x) _ hq
    have hread : r.read o (P o q x) = 𝟘 := by
        rw [FFMixedProfileRow.read,ffReadExtra,hz,mul_zero]
    rw [ff_mixed_read_reflection,hread,mul_zero,zero_add]

theorem ff_mixed_read_run_omitted_zero_iff (o : N) {b : TreeN}
    (r : FFMixedProfileRow b) (qs : List OmegaHaarAnchorIndex)
    (hq : ∀ q, q ∈ qs → ∀ n, ¬ InL (ffExtraEdge o b r.word r.marker.idx)
        (omegaSectorEdgeCut TreeN.zero q.root (r248Arity q.b) n))
    (x : OmegaHaarNamedEnergyCompletion o) :
    r.read o (p3exRunCuts o qs x) = 𝟘 ↔ r.read o x = 𝟘 := by
    induction qs generalizing x with
    | nil => exact Iff.rfl
    | cons q qs ih =>
        change r.read o (p3exRunCuts o qs (omegaHaarCompletion_reflection o q x)) = 𝟘 ↔ _
        rw [ih (fun s hs => hq s (List.mem_cons_of_mem _ hs)),
            ff_mixed_read_omitted_reflection o r q x (hq q (List.mem_cons_self ..))]
        constructor
        · intro h
          have hh := congrArg (fun z : TreeR QStar => -z) h
          rw [neg_neg,neg_zero] at hh
          exact hh
        · intro h
          rw [h,neg_zero]

theorem ff_mixed_return_requires_marker_access (o : N) {b : TreeN}
    (r : FFMixedProfileRow b) (qs : List OmegaHaarAnchorIndex)
    (x : OmegaHaarNamedEnergyCompletion o)
    (hqs : ∀ q, q ∈ qs → TreeN.PathLT q.b r.partner)
    (hr : r.read o x ≠ 𝟘) :
    ¬ P o (r249Base o b) (p3exRunCuts o qs x) = p3exRunCuts o qs x := by
    intro hy
    apply hr
    apply (ff_mixed_read_run_omitted_zero_iff o r qs
        (fun s hs => ff_every_cut_omits_large_label s _ (ff_mixed_marker_omitted r s.b (hqs s hs))) x).mp
    exact ff_mixed_read_base o r _ hy

theorem ff_mixed_active_wide (o : N) {b : TreeN} (r : FFMixedProfileRow b) :
    r.read o (omegaHaarCompletion_reflection o (r249Deep o b r.partner r.word)
        (r249Eval o b r.tail r.head)) = omegaRealTwo := by
    have hx : P o (r249Base o b) (r249Eval o b r.tail r.head) = r249Eval o b r.tail r.head :=
        r228_block_fixed o (r249Base o b) r.tail _
    have hq : P o (r249Deep o b r.partner r.word) (r249Eval o b r.tail r.head) = r.profile o :=
        p3ex_probe_from_parent o b r.partner (TreeN.le_of_lt r.bigger) r.head r.tail
    rw [ff_mixed_read_reflection,hq,ff_mixed_read_own,ff_mixed_read_base o r _ hx,
        mul_one,neg_zero,add_zero]

theorem ff_mixed_real_two_nonzero : (omegaRealTwo : TreeR QStar) ≠ 𝟘 := by
    intro ht
    change TreeR.ofQ (𝟙+𝟙 : QStar) = 𝟘 at ht
    exact two_ne_zero' (TreeR.ofQ_injective (ht.trans TreeR.ofQ_zero.symm))

theorem ff_mixed_active_wide_no_narrow_return (o : N) {b : TreeN}
    (r : FFMixedProfileRow b)
    (qs : List OmegaHaarAnchorIndex) (hqs : ∀ q, q ∈ qs → TreeN.PathLT q.b r.partner) :
    ¬ (let y := p3exRunCuts o qs (omegaHaarCompletion_reflection o
            (r249Deep o b r.partner r.word) (r249Eval o b r.tail r.head))
       P o (r249Base o b) y = y) := by
    have hz : r.read o (omegaHaarCompletion_reflection o (r249Deep o b r.partner r.word)
        (r249Eval o b r.tail r.head)) ≠ 𝟘 := by
        rw [ff_mixed_active_wide]
        exact ff_mixed_real_two_nonzero
    exact ff_mixed_return_requires_marker_access o r qs _ hqs hz

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mixed_deep_anchor_le
#print axioms LocalStar.Rootless.ff_mixed_profile_project_descendant
#print axioms LocalStar.Rootless.ff_mixed_profile_pair_descendant

#print axioms LocalStar.Rootless.ff_mixed_reflection_descendant
#print axioms LocalStar.Rootless.ff_mixed_descendant_ignores_prior_reflection

#print axioms LocalStar.Rootless.ff_mixed_read_reflection

#print axioms LocalStar.Rootless.ff_mixed_read_omitted_reflection
#print axioms LocalStar.Rootless.ff_mixed_read_run_omitted_zero_iff
#print axioms LocalStar.Rootless.ff_mixed_active_wide_no_narrow_return

#print axioms LocalStar.Rootless.ff_mixed_return_requires_marker_access
#print axioms LocalStar.Rootless.ff_mixed_active_wide
#print axioms LocalStar.Rootless.ff_mixed_real_two_nonzero
