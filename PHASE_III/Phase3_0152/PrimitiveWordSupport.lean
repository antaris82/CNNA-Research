import Phase3_0151.CrossedDyads
import Phase3_0149.ComplementWordResponse
import Phase3_0152.PrimitiveWordEval
import LocalStar.Classification
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
import Phase3_0119.SelectionTransport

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
local notation "C" => omegaHaarCompletion_commutator

def p3psSilent (p : N) (tests : List (H p)) (x : H p) : Prop :=
    ∀ v, v ∈ tests → ip p x v = 𝟘

theorem p3ps_count_append {α : Type} (s t : List α) :
    LocalStar.countL (s ++ t) = LocalStar.countL s + LocalStar.countL t := by
    rw [← p3wl_appL_eq_append, LocalStar.countL_appL]

theorem p3ps_count_map {α β : Type} (f : α → β) (s : List α) :
    LocalStar.countL (s.map f) = LocalStar.countL s := by
    induction s with
    | nil => rfl
    | cons a s ih => exact congrArg TreeN.succ ih

theorem p3ps_commutes_reflection (p : N) (q a : OmegaHaarAnchorIndex) (x : H p)
    (h : P p q (P p a x) = P p a (P p q x)) :
    P p q (R p a x) = R p a (P p q x) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,h]

theorem p3ps_crossed_pair (p o : N) (b d : TreeN) (hd : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (ρ : R248Word b) :
    let a := r249Base o b
    let q := r249Deep o b d (c::ρ)
    let e := r249Eta o b (c::ρ)
    let f := p3qdFeed o b d c ρ e
    ∀ x : H p, p3psSilent p [B o p e,B o p f] x →
        P p a (P p q x) = P p q (P p a x) := by
    intro a q e f x hx
    have h₁ : ip o (B p o x) e = 𝟘 := by
        have h := r252_rebase_pair o p (B p o x) e
        rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id] at h
        exact h.symm.trans (hx _ (by simp only [List.mem_cons, true_or]))
    have h₂ : ip o (B p o x) f = 𝟘 := by
        have h := r252_rebase_pair o p (B p o x) f
        rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id] at h
        exact h.symm.trans (hx _ (by simp only [List.mem_cons, true_or, or_true]))
    have hC : C o a q (B p o x) = Z o := by
        change C o (r249Base o b) (r249Deep o b d (c::ρ)) (B p o x) = Z o
        rw [p3qd_commutator_dyads o b d c ρ hd]
        change D o
            (omegaHaarCompletion_scale o (r249CK b (c::ρ)*ip o f (B p o x)) e)
            (omegaHaarCompletion_scale o (r249CK b (c::ρ)*ip o (B p o x) e) f) = Z o
        rw [omegaHaarCompletion_pair_comm o f (B p o x),h₁,h₂,mul_zero,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]
        exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl
    have he := (omegaHaarCompletion_difference_zero_iff o _ _).mp hC
    change P o a (P o q (B p o x)) = P o q (P o a (B p o x)) at he
    have ht := congrArg (B o p) he
    rw [omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_rebase,
        omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_rebase,
        omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id] at ht
    exact ht

theorem p3ps_cut_pair (p : N) (q a : OmegaHaarAnchorIndex) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) TreeN.two ∧
        (∀ x, p3psSilent p tests x → P p q (P p a x) = P p a (P p q x)) ∧
        (¬ R251Cross q a → ¬ R251Cross a q → tests = []) := by
    rcases r251_sector_cases q a with h | h | h | h | h
    · exact ⟨[], TreeN.zero_le _, fun x _ =>
          (omegaHaarCompletion_reminimize_nested_down p q a h x).trans
            (omegaHaarCompletion_reminimize_nested_up p q a h x).symm,fun _ _ => rfl⟩
    · exact ⟨[], TreeN.zero_le _,fun x _ =>
          (omegaHaarCompletion_reminimize_nested_up p a q h x).trans
            (omegaHaarCompletion_reminimize_nested_down p a q h x).symm,fun _ _ => rfl⟩
    · exact ⟨[],TreeN.zero_le _,fun x _ =>
          (omegaHaarCompletion_reminimize_disjoint_zero p q a x h).trans
            (omegaHaarCompletion_reminimize_disjoint_zero p a q x (fun e => (h e).elim Or.inr Or.inl)).symm,
          fun _ _ => rfl⟩
    · have h' := h
      obtain ⟨o,b,d,c,ρ,hd,rfl,rfl⟩ := h'
      exact ⟨_,TreeN.le_refl _,p3ps_crossed_pair p o b d hd c ρ,fun hn _ => (hn h).elim⟩
    · have h' := h
      obtain ⟨o,b,d,c,ρ,hd,rfl,rfl⟩ := h'
      exact ⟨_,TreeN.le_refl _,fun x hx => (p3ps_crossed_pair p o b d hd c ρ x hx).symm,
          fun _ hn => (hn h).elim⟩

theorem p3ps_silent_pull_reflection (p : N) (a : OmegaHaarAnchorIndex) (t : List (H p)) (x : H p)
    (h : p3psSilent p (t.map (R p a)) x) :
    p3psSilent p t (R p a x) := by
    intro v hv
    rw [omegaHaarCompletion_reflection_selfAdjoint]
    exact h _ (List.mem_map_of_mem hv)

theorem p3ps_word_from_cuts (p : N) (q : OmegaHaarAnchorIndex) (cuts : List OmegaHaarAnchorIndex) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (TreeN.two * LocalStar.countL cuts) ∧
        ∀ x, p3psSilent p tests x → P p q (p3psWord p cuts x) = p3psWord p cuts (P p q x) := by
    induction cuts with
    | nil =>
        exact ⟨[],TreeN.le_refl _,fun _ _ => rfl⟩
    | cons a cuts ih =>
        obtain ⟨s,hs,hh,_⟩ := p3ps_cut_pair p q a
        obtain ⟨t,ht,htest⟩ := ih
        refine ⟨s ++ t.map (R p a),?_,?_⟩
        · rw [p3ps_count_append,p3ps_count_map]
          change TreeN.PathLE (LocalStar.countL s + LocalStar.countL t) (TreeN.two * TreeN.succ (LocalStar.countL cuts))
          rw [TreeN.mul_succ]
          exact TreeN.le_trans (TreeN.add_le_add_right _ hs) (TreeN.add_le_add_left _ ht)
        · intro x hx
          have hxs : p3psSilent p s x := fun v hv => hx v (List.mem_append_left _ hv)
          have hxt : p3psSilent p (t.map (R p a)) x :=
              fun v hv => hx v (List.mem_append_right _ hv)
          change P p q (p3psWord p cuts (R p a x)) = p3psWord p cuts (R p a (P p q x))
          rw [htest _ (p3ps_silent_pull_reflection p a t x hxt),p3ps_commutes_reflection p q a x (hh x hxs)]

def p3psCrossingMarks (q : OmegaHaarAnchorIndex) (cuts : List (OmegaHaarAnchorIndex × Bool)) : Prop :=
    ∀ a, (a,false) ∈ cuts → ¬ R251Cross q a ∧ ¬ R251Cross a q

def p3psMarkedCount : List (OmegaHaarAnchorIndex × Bool) → TreeN
    | [] => TreeN.zero
    | (_, flag)::cuts => (if flag then TreeN.one else TreeN.zero) + p3psMarkedCount cuts

theorem p3ps_word_marked (p : N) (q : OmegaHaarAnchorIndex) (cuts : List (OmegaHaarAnchorIndex × Bool))
    (ok : p3psCrossingMarks q cuts) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (TreeN.two * p3psMarkedCount cuts) ∧
        ∀ x, p3psSilent p tests x →
            P p q (p3psWord p (cuts.map Prod.fst) x) = p3psWord p (cuts.map Prod.fst) (P p q x) := by
    induction cuts with
    | nil => exact ⟨[],TreeN.zero_le _,fun _ _ => rfl⟩
    | cons ab cuts ih =>
        rcases ab with ⟨a,flag⟩
        obtain ⟨s,hs,hh,hn⟩ := p3ps_cut_pair p q a
        obtain ⟨t,ht,htest⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
        have hb : TreeN.PathLE (LocalStar.countL s) (TreeN.two * (if flag then TreeN.one else TreeN.zero)) := by
            cases flag with
            | false =>
                obtain ⟨hl,hr⟩ := ok a (List.mem_cons_self ..)
                rw [hn hl hr]
                change TreeN.PathLE TreeN.zero (TreeN.two * TreeN.zero)
                exact TreeN.zero_le _
            | true =>
                change TreeN.PathLE (LocalStar.countL s) (TreeN.two * TreeN.one)
                rw [TreeN.mul_one]
                exact hs
        refine ⟨s ++ t.map (R p a),?_,?_⟩
        · rw [p3ps_count_append,p3ps_count_map,p3psMarkedCount,TreeN.left_distrib]
          exact TreeN.le_trans (TreeN.add_le_add_right _ hb) (TreeN.add_le_add_left _ ht)
        · intro x hx
          have hxs : p3psSilent p s x := fun v hv => hx v (List.mem_append_left _ hv)
          have hxt : p3psSilent p (t.map (R p a)) x :=
              fun v hv => hx v (List.mem_append_right _ hv)
          change P p q (p3psWord p (cuts.map Prod.fst) (R p a x)) =
              p3psWord p (cuts.map Prod.fst) (R p a (P p q x))
          rw [htest _ (p3ps_silent_pull_reflection p a t x hxt),p3ps_commutes_reflection p q a x (hh x hxs)]

theorem p3ps_reflect_zero (p : N) (a : OmegaHaarAnchorIndex) : R p a (Z p) = Z p := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zeroVector]
    exact (omegaHaarCompletion_difference_zero_iff p (Z p) (Z p)).mpr rfl

theorem p3ps_word_fix (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p)
    (hx : ∀ a, a ∈ cuts → R p a x = x) : p3psWord p cuts x = x := by
    induction cuts with
    | nil => rfl
    | cons a cuts ih =>
        change p3psWord p cuts (R p a x) = x
        rw [hx a (List.mem_cons_self ..)]
        exact ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))

theorem p3ps_word_zero (p : N) (cuts : List OmegaHaarAnchorIndex) : p3psWord p cuts (Z p) = Z p :=
    p3ps_word_fix p cuts (Z p) (fun a _ => p3ps_reflect_zero p a)

theorem p3ps_word_with_transport (p : N) (q : OmegaHaarAnchorIndex) (cuts : List OmegaHaarAnchorIndex) (k : TreeZ) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (TreeN.two * LocalStar.countL cuts) ∧
        ∀ x, p3psSilent p tests x → P p q (p3selTransport k p x) = Z p →
            P p q (p3psWord p cuts (p3selTransport k p x)) = Z p := by
    obtain ⟨tests,hn,h⟩ := p3ps_word_from_cuts p q cuts
    refine ⟨tests.map (p3selTransport (-k) p),by rw [p3ps_count_map]; exact hn,?_⟩
    intro x hx hq
    have hc : p3psSilent p tests (p3selTransport k p x) := by
        intro v hv
        have he := p3sel_transport_pair k p x (p3selTransport (-k) p v)
        rw [p3sel_transport_right_inverse] at he
        exact he.trans (hx _ (List.mem_map_of_mem hv))
    rw [h _ hc,hq,p3ps_word_zero]

abbrev P3psStep := Sum OmegaHaarAnchorIndex TreeZ

def p3psMixedWord (p : N) (word : List P3psStep) (x : H p) : H p :=
    word.foldl (fun y a => a.elim (fun q => R p q y) (fun k => p3selTransport k p y)) x

def p3psNormalize : List P3psStep → TreeZ × List OmegaHaarAnchorIndex
    | [] => (TreeZ.zeroZ,[])
    | .inl a::rest =>
        let ns := p3psNormalize rest
        (ns.1,r237TranslateAnchor (-ns.1) a :: ns.2)
    | .inr k::rest =>
        let ns := p3psNormalize rest
        (ns.1 + k,ns.2)

def p3psElementaryCount : List P3psStep → TreeN
    | [] => TreeN.zero
    | .inl _::rest => TreeN.succ (p3psElementaryCount rest)
    | .inr _::rest => p3psElementaryCount rest

theorem p3ps_normal_count (word : List P3psStep) :
    LocalStar.countL (p3psNormalize word).2 = p3psElementaryCount word := by
    induction word with
    | nil => rfl
    | cons h w ih =>
        cases h with
        | inl a => exact congrArg TreeN.succ ih
        | inr k => exact ih

theorem p3ps_zero_translate (u : N) : omegaTranslate TreeN.zero TreeZ.zeroZ u = u := by
    cases u with
    | spine z =>
        change OmegaNode.spine (z + TreeZ.zeroZ) = OmegaNode.spine z
        rw [TreeZ.add_comm',TreeZ.zero_add']
    | side z c h w =>
        change OmegaNode.side (z + TreeZ.zeroZ) c h w = OmegaNode.side z c h w
        rw [TreeZ.add_comm',TreeZ.zero_add']

theorem p3ps_zero_transport (p : N) (x : H p) : p3selTransport TreeZ.zeroZ p x = x := by
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    apply omegaPinnedReal_ext
    intro v
    rw [p3sel_transport_at,p3ps_zero_translate,p3ps_zero_translate]
    rw [(omegaHaarNamedEnergyCompletion_pinned p x).gauge,neg_zero,add_zero]

theorem p3ps_transport_pull_test (p : N) (k : TreeZ) (x y : H p) :
    ip p y (p3selTransport k p x) = ip p (p3selTransport (-k) p y) x := by
    have h := p3sel_transport_pair k p (p3selTransport (-k) p y) x
    rw [p3sel_transport_right_inverse] at h
    exact h

theorem p3ps_transport_reflection (p : N) (k : TreeZ) (a : OmegaHaarAnchorIndex) (x : H p) :
    p3selTransport k p (R p a x) = R p (r237TranslateAnchor (-k) a) (p3selTransport k p x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [p3ps_transport_pull_test,omegaHaarCompletion_pair_reflection_right,
        omegaHaarCompletion_pair_reflection_right,
        ← p3sel_transport_covariant, p3ps_transport_pull_test,p3ps_transport_pull_test]

theorem p3ps_normal_eval (p : N) (word : List P3psStep) (x : H p) :
    p3psMixedWord p word x =
      p3psWord p (p3psNormalize word).2 (p3selTransport (p3psNormalize word).1 p x) := by
    induction word generalizing x with
    | nil => exact (p3ps_zero_transport p x).symm
    | cons h w ih =>
        cases h with
        | inl a =>
            change p3psMixedWord p w (R p a x) =
                p3psWord p (p3psNormalize w).2
                    (R p (r237TranslateAnchor (-(p3psNormalize w).1) a)
                        (p3selTransport (p3psNormalize w).1 p x))
            rw [ih,p3ps_transport_reflection]
        | inr k =>
            change p3psMixedWord p w (p3selTransport k p x) =
                p3psWord p (p3psNormalize w).2 (p3selTransport ((p3psNormalize w).1+k) p x)
            rw [ih,p3sel_transport_composition]

theorem p3ps_mixed_target_silence (p : N) (q : OmegaHaarAnchorIndex) (word : List P3psStep) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (TreeN.two * p3psElementaryCount word) ∧
        ∀ x, p3psSilent p tests x → P p q (p3selTransport (p3psNormalize word).1 p x) = Z p →
            P p q (p3psMixedWord p word x) = Z p := by
    obtain ⟨tests,hn,h⟩ := p3ps_word_with_transport p q (p3psNormalize word).2 (p3psNormalize word).1
    rw [p3ps_normal_count] at hn
    refine ⟨tests,hn,?_⟩
    intro x hx hq
    rw [p3ps_normal_eval]
    exact h x hx hq

theorem p3ps_mixed_marked_target_silence (p : N) (q : OmegaHaarAnchorIndex) (word : List P3psStep)
    (marks : List (OmegaHaarAnchorIndex × Bool)) (hm : marks.map Prod.fst = (p3psNormalize word).2)
    (ok : p3psCrossingMarks q marks) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (TreeN.two * p3psMarkedCount marks) ∧
        ∀ x, p3psSilent p tests x → P p q (p3selTransport (p3psNormalize word).1 p x) = Z p →
            P p q (p3psMixedWord p word x) = Z p := by
    let k := (p3psNormalize word).1
    obtain ⟨tests,hn,h⟩ := p3ps_word_marked p q marks ok
    rw [hm] at h
    refine ⟨tests.map (p3selTransport (-k) p),by rw [p3ps_count_map]; exact hn,?_⟩
    intro x hx hq
    have hc : p3psSilent p tests (p3selTransport k p x) := by
        intro v hv
        rw [omegaHaarCompletion_pair_comm p _ v,p3ps_transport_pull_test,omegaHaarCompletion_pair_comm p _ x]
        exact hx _ (List.mem_map_of_mem hv)
    rw [p3ps_normal_eval,h _ hc,hq,p3ps_word_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ps_commutes_reflection
#print axioms LocalStar.Rootless.p3ps_crossed_pair
#print axioms LocalStar.Rootless.p3ps_cut_pair
#print axioms LocalStar.Rootless.p3ps_silent_pull_reflection
#print axioms LocalStar.Rootless.p3ps_word_from_cuts
#print axioms LocalStar.Rootless.p3ps_word_zero
#print axioms LocalStar.Rootless.p3ps_word_with_transport
#print axioms LocalStar.Rootless.p3ps_word_marked
#print axioms LocalStar.Rootless.p3ps_reflect_zero
#print axioms LocalStar.Rootless.p3ps_word_fix
#print axioms LocalStar.Rootless.p3ps_normal_count
#print axioms LocalStar.Rootless.p3ps_zero_translate
#print axioms LocalStar.Rootless.p3ps_zero_transport
#print axioms LocalStar.Rootless.p3ps_transport_pull_test
#print axioms LocalStar.Rootless.p3ps_transport_reflection
#print axioms LocalStar.Rootless.p3ps_normal_eval
#print axioms LocalStar.Rootless.p3ps_mixed_target_silence
#print axioms LocalStar.Rootless.p3ps_mixed_marked_target_silence

#print axioms LocalStar.Rootless.p3ps_count_append
#print axioms LocalStar.Rootless.p3ps_count_map
