import Phase3_0152.PrimitiveWordSupport

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_rebase

private theorem p3dp_rebase_zero (p o : N) : B p o (Z p) = Z o := by
    apply omegaHaarCompletion_pair_ext o
    intro y
    have h := r252_rebase_pair p o (Z p) (B o p y)
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
        omegaHaarCompletion_pair_zero_left] at h
    rw [omegaHaarCompletion_pair_comm o y (B p o (Z p)), h,
        omegaHaarCompletion_pair_comm o y (Z o),omegaHaarCompletion_pair_zero_left]

private theorem p3dp_dark_rebase (p o : N) (q : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p q x = Z p) : P o q (B p o x) = Z o := by
    rw [← omegaHaarCompletion_reminimize_rebase,hx,p3dp_rebase_zero]

private theorem p3dp_rebase_probe (p o : N) (e : H o) (x : H p)
    (h : p3psSilent p [B o p e] x) : ip o (B p o x) e = 𝟘 := by
    have hh := r252_rebase_pair o p (B p o x) e
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id] at hh
    exact hh.symm.trans (h _ (List.mem_cons_self ..))

private theorem p3dp_dark_project (p : N) (q a : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p q x = Z p) (h : P p q (P p a x) = Z p) : P p q (R p a x) = Z p := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,h,hx,
        omegaHaarCompletion_scale_zeroVector]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem p3dp_cross_deep (p o : N) (b d : TreeN) (hd : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x : H p)
    (hx : P p (r249Deep o b d (c::ρ)) x = Z p)
    (hs : p3psSilent p [B o p (r249Eta o b (c::ρ))] x) :
    P p (r249Deep o b d (c::ρ)) (R p (r249Base o b) x) = Z p := by
    apply p3dp_dark_project _ _ _ _ hx
    have hz := p3dp_dark_rebase p o _ x hx
    have hle : OmegaHaarAnchorLE (r249Deep o b b (c::ρ)) (r249Deep o b d (c::ρ)) :=
        ⟨TreeN.le_of_lt hd,OmegaSelectedWordReach.origin⟩
    have hm : P o (r249Deep o b b (c::ρ)) (B p o x) = Z o := by
        rw [← omegaHaarCompletion_reminimize_nested_down o _ _ hle (B p o x),hz,
            omegaHaarCompletion_reminimize_zero]
    have h := p3qd_feed_dyad o b d c ρ hd (B p o x)
    rw [p3dp_rebase_probe p o _ x hs,mul_zero,omegaHaarCompletion_scale_zero] at h
    unfold p3qdFeed at h
    have hp := (omegaHaarCompletion_difference_zero_iff o _ _).mp h
    rw [hm] at hp
    have hr := congrArg (B o p) hp
    rw [← omegaHaarCompletion_reminimize_rebase, ← omegaHaarCompletion_reminimize_rebase,
        omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,p3dp_rebase_zero] at hr
    exact hr

theorem p3dp_cross_base (p o : N) (b d : TreeN) (hd : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x : H p)
    (hx : P p (r249Base o b) x = Z p)
    (hs : p3psSilent p [B o p (p3qdFeed o b d c ρ (r249Eta o b (c::ρ)))] x) :
    P p (r249Base o b) (R p (r249Deep o b d (c::ρ)) x) = Z p := by
    apply p3dp_dark_project _ _ _ _ hx
    have hz := p3dp_dark_rebase p o _ x hx
    have hle : OmegaHaarAnchorLE (r249Deep o b b (c::ρ)) (r249Base o b) :=
        ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨c::ρ,rfl⟩⟩
    have hm : P o (r249Deep o b b (c::ρ)) (B p o x) = Z o := by
        rw [← omegaHaarCompletion_reminimize_nested_down o _ _ hle (B p o x),hz,
            omegaHaarCompletion_reminimize_zero]
    have h := p3qd_flip_dyad o b d c ρ hd (B p o x)
    rw [omegaHaarCompletion_pair_comm o _ (B p o x),p3dp_rebase_probe p o _ x hs,mul_zero,
        omegaHaarCompletion_scale_zero] at h
    have hp := (omegaHaarCompletion_difference_zero_iff o _ _).mp h
    rw [hm] at hp
    have hr := congrArg (B o p) hp
    rw [← omegaHaarCompletion_reminimize_rebase, ← omegaHaarCompletion_reminimize_rebase,
        omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,p3dp_rebase_zero] at hr
    exact hr

theorem p3dp_cut (p : N) (q a : OmegaHaarAnchorIndex) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) TreeN.one ∧
        (∀ x, P p q x = Z p → p3psSilent p tests x → P p q (R p a x) = Z p) ∧
        (¬ R251Cross q a → ¬ R251Cross a q → tests = []) := by
    have hc : ∀ x, P p q x = Z p → P p q (P p a x) = P p a (P p q x) →
        P p q (R p a x) = Z p := by
        intro x hx h
        rw [p3ps_commutes_reflection p q a x h,hx,p3ps_reflect_zero]
    rcases r251_sector_cases q a with h | h | h | h | h
    · exact ⟨[],TreeN.zero_le _,fun x hx _ => hc x hx
          ((omegaHaarCompletion_reminimize_nested_down p q a h x).trans
            (omegaHaarCompletion_reminimize_nested_up p q a h x).symm),fun _ _ => rfl⟩
    · exact ⟨[],TreeN.zero_le _,fun x hx _ => hc x hx
          ((omegaHaarCompletion_reminimize_nested_up p a q h x).trans
            (omegaHaarCompletion_reminimize_nested_down p a q h x).symm),fun _ _ => rfl⟩
    · exact ⟨[],TreeN.zero_le _,fun x hx _ => hc x hx
          ((omegaHaarCompletion_reminimize_disjoint_zero p q a x h).trans
          (omegaHaarCompletion_reminimize_disjoint_zero p a q x (fun e => (h e).elim Or.inr Or.inl)).symm),
          fun _ _ => rfl⟩
    · have h' := h
      obtain ⟨o,b,d,c,ρ,hd,rfl,rfl⟩ := h'
      exact ⟨_,TreeN.le_refl _,p3dp_cross_base p o b d hd c ρ,fun hn _ => (hn h).elim⟩
    · have h' := h
      obtain ⟨o,b,d,c,ρ,hd,rfl,rfl⟩ := h'
      exact ⟨_,TreeN.le_refl _,p3dp_cross_deep p o b d hd c ρ,fun _ hn => (hn h).elim⟩

theorem p3dp_marked (p : N) (q : OmegaHaarAnchorIndex) (cuts : List (OmegaHaarAnchorIndex × Bool))
    (ok : p3psCrossingMarks q cuts) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (p3psMarkedCount cuts) ∧
        ∀ x, P p q x = Z p → p3psSilent p tests x → P p q (p3psWord p (cuts.map Prod.fst) x) = Z p := by
    induction cuts with
    | nil => exact ⟨[],TreeN.le_refl _,fun _ hx _ => hx⟩
    | cons ab cuts ih =>
        rcases ab with ⟨a,flag⟩
        obtain ⟨s,hs,hh,hn⟩ := p3dp_cut p q a
        obtain ⟨t,ht,htest⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
        have hb : TreeN.PathLE (LocalStar.countL s) (if flag then TreeN.one else TreeN.zero) := by
            cases flag with
            | false =>
                obtain ⟨hl,hr⟩ := ok a (List.mem_cons_self ..)
                rw [hn hl hr]
                exact TreeN.le_refl _
            | true => exact hs
        refine ⟨s ++ t.map (R p a),?_,?_⟩
        · rw [p3ps_count_append,p3ps_count_map,p3psMarkedCount]
          exact TreeN.le_trans (TreeN.add_le_add_right _ hb) (TreeN.add_le_add_left _ ht)
        · intro x hx htst
          have hxs : p3psSilent p s x := fun v hv => htst v (List.mem_append_left _ hv)
          have hxt : p3psSilent p (t.map (R p a)) x :=
              fun v hv => htst v (List.mem_append_right _ hv)
          exact htest _ (hh x hx hxs) (p3ps_silent_pull_reflection p a t x hxt)

theorem p3dp_mixed (p : N) (q : OmegaHaarAnchorIndex) (word : List P3psStep)
    (marks : List (OmegaHaarAnchorIndex × Bool)) (hm : marks.map Prod.fst = (p3psNormalize word).2)
    (ok : p3psCrossingMarks q marks) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (p3psMarkedCount marks) ∧
        ∀ x, P p q (p3selTransport (p3psNormalize word).1 p x) = Z p → p3psSilent p tests x →
            P p q (p3psMixedWord p word x) = Z p := by
    let k := (p3psNormalize word).1
    obtain ⟨tests,hn,h⟩ := p3dp_marked p q marks ok
    rw [hm] at h
    refine ⟨tests.map (p3selTransport (-k) p),by rw [p3ps_count_map]; exact hn,?_⟩
    intro x hq hx
    have hc : p3psSilent p tests (p3selTransport k p x) := by
        intro v hv
        rw [omegaHaarCompletion_pair_comm p _ v,p3ps_transport_pull_test,omegaHaarCompletion_pair_comm p _ x]
        exact hx _ (List.mem_map_of_mem hv)
    rw [p3ps_normal_eval]
    exact h _ hq hc

theorem p3dp_marked_count_le (cuts : List (OmegaHaarAnchorIndex × Bool)) :
    TreeN.PathLE (p3psMarkedCount cuts) (LocalStar.countL (cuts.map Prod.fst)) := by
    induction cuts with
    | nil => exact TreeN.le_refl _
    | cons ab cuts ih =>
        rcases ab with ⟨a,flag⟩
        cases flag with
        | false =>
            change TreeN.PathLE (TreeN.zero + p3psMarkedCount cuts)
                (TreeN.succ (LocalStar.countL (cuts.map Prod.fst)))
            rw [TreeN.zero_add]
            exact TreeN.le_trans ih (TreeN.le_of_lt (TreeN.lt_succ_self _))
        | true =>
            change TreeN.PathLE (TreeN.one + p3psMarkedCount cuts)
                (TreeN.succ (LocalStar.countL (cuts.map Prod.fst)))
            rw [TreeN.one_add]
            exact TreeN.PathLE.succ_le _ _ ih

theorem p3dp_mixed_length (p : N) (q : OmegaHaarAnchorIndex) (word : List P3psStep) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (p3psElementaryCount word) ∧
        ∀ x, P p q (p3selTransport (p3psNormalize word).1 p x) = Z p → p3psSilent p tests x →
            P p q (p3psMixedWord p word x) = Z p := by
    let marks := (p3psNormalize word).2.map (fun a => (a,true))
    have hm : marks.map Prod.fst = (p3psNormalize word).2 := by
        unfold marks
        rw [List.map_map]
        exact List.map_id _
    have hok : p3psCrossingMarks q marks := by
        intro a ha
        obtain ⟨b,_,h⟩ := List.mem_map.mp ha
        have hh : true = false := congrArg Prod.snd h
        cases hh
    obtain ⟨tests,h,hx⟩ := p3dp_mixed p q word marks hm hok
    have hc := p3dp_marked_count_le marks
    rw [hm,p3ps_normal_count] at hc
    exact ⟨tests,TreeN.le_trans h hc,hx⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dp_cross_deep
#print axioms LocalStar.Rootless.p3dp_cross_base
#print axioms LocalStar.Rootless.p3dp_cut
#print axioms LocalStar.Rootless.p3dp_marked
#print axioms LocalStar.Rootless.p3dp_mixed

#print axioms LocalStar.Rootless.p3dp_marked_count_le
#print axioms LocalStar.Rootless.p3dp_mixed_length
