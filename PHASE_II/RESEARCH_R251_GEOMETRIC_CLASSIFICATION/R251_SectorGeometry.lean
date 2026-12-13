import RESEARCH_R237_GENESIS_DYNAMICS.R237_CrossedSectors
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def R251EdgeDisjoint (a d : OmegaHaarAnchorIndex) : Prop :=
  ∀ e : OmegaOrientedEdge TreeN.zero,
    (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) ∨
    (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero d.root (r248Arity d.b) n))

def R251Overlap (a d : OmegaHaarAnchorIndex) : Prop :=
  ∃ (e : OmegaOrientedEdge TreeN.zero) (m n : TreeN),
    InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) m) ∧
    InL e (omegaSectorEdgeCut TreeN.zero d.root (r248Arity d.b) n)

def R251Cross (a d : OmegaHaarAnchorIndex) : Prop :=
  ∃ (o : OmegaNode TreeN.zero) (b f : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b),
    TreeN.PathLT b f ∧ a = r249Base o b ∧ d = r249Deep o b f (x::ρ)

theorem r251_word_image_or_not (q : TreeN) (w : Word TreeN) :
    (∃ v : Word (Child q), ArityEmbedding.wordOmega v = w) ∨
    ¬ (∃ v : Word (Child q), ArityEmbedding.wordOmega v = w) := by
  induction w with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons c w ih =>
    cases TreeN.le_or_lt q c with
    | inl h =>
      apply Or.inr
      rintro ⟨v,hv⟩
      cases v with
      | nil => cases hv
      | cons j v =>
        have he : j.idx :: ArityEmbedding.wordOmega v = c :: w := hv
        have hj := (List.cons.inj he).1
        exact TreeN.not_lt_of_le h (hj ▸ j.lt)
    | inr h =>
      cases ih with
      | inl hw =>
        obtain ⟨v,hv⟩ := hw
        exact Or.inl ⟨(⟨c,h⟩ : Child q)::v,congrArg (List.cons c) hv⟩
      | inr hw =>
        apply Or.inr
        rintro ⟨v,hv⟩
        cases v with
        | nil => cases hv
        | cons j v =>
          have he : j.idx :: ArityEmbedding.wordOmega v = c :: w := hv
          exact hw ⟨v,(List.cons.inj he).2⟩

theorem r251_reach_or_not (a v : OmegaNode TreeN.zero) (q : TreeN) :
    OmegaSelectedWordReach TreeN.zero a q v ∨ ¬ OmegaSelectedWordReach TreeN.zero a q v := by
  cases omegaConeDecidable a v with
  | isFalse h =>
    apply Or.inr
    intro hr
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero a q v).mp hr
    exact h ⟨ArityEmbedding.wordOmega w,hw⟩
  | isTrue h =>
    obtain ⟨u,hu⟩ := h
    cases r251_word_image_or_not q u with
    | inl h =>
      obtain ⟨w,hw⟩ := h
      exact Or.inl ((omegaSelectedWordReach_iff_image TreeN.zero a q v).mpr
        ⟨w,(congrArg (omegaDescend TreeN.zero a) hw).trans hu⟩)
    | inr h =>
      apply Or.inr
      intro hr
      obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero a q v).mp hr
      exact h ⟨w,omegaDescend_word_injective TreeN.zero a _ _ (hw.trans hu.symm)⟩

theorem r251_anchor_le_or_not (a d : OmegaHaarAnchorIndex) :
    OmegaHaarAnchorLE a d ∨ ¬ OmegaHaarAnchorLE a d := by
  cases TreeN.le_or_lt a.b d.b with
  | inr h => exact Or.inr (fun he => TreeN.not_lt_of_le he.1 h)
  | inl h =>
    cases r251_reach_or_not d.root a.root (r248Arity d.b) with
    | inl hr => exact Or.inl ⟨h,hr⟩
    | inr hr => exact Or.inr (fun he => hr he.2)

theorem r251_edge_source_reach (a : OmegaHaarAnchorIndex) (e : OmegaOrientedEdge TreeN.zero) (n : TreeN)
    (h : InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
    OmegaSelectedWordReach TreeN.zero a.root (r248Arity a.b) e.1 := by
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero _ _ _ e h
  exact (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨w,(congrArg Prod.fst hw).symm⟩

theorem r251_disjoint_of_no_reach (a d : OmegaHaarAnchorIndex)
    (ha : ¬ OmegaSelectedWordReach TreeN.zero a.root (r248Arity a.b) d.root)
    (hd : ¬ OmegaSelectedWordReach TreeN.zero d.root (r248Arity d.b) a.root) : R251EdgeDisjoint a d := by
  intro e
  cases r251_reach_or_not a.root e.1 (r248Arity a.b) with
  | inr h => exact Or.inl (fun n he => h (r251_edge_source_reach a e n he))
  | inl h =>
    apply Or.inr
    intro n he
    exact (r237_overlapping_roots a d e.1 h (r251_edge_source_reach d e n he)).elim ha hd

theorem r251_overlap_of_reach (a d : OmegaHaarAnchorIndex)
    (h : OmegaSelectedWordReach TreeN.zero a.root (r248Arity a.b) d.root) : R251Overlap a d := by
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
  let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
  let f : Child (r248Arity d.b) := Child.first (TreeN.zero_lt_succ _)
  let e := omegaSelectedPrimitiveEdge TreeN.zero a.root w c
  refine ⟨e,TreeN.succ (Word.depth w),TreeN.one,omegaSectorEdgeCut_contains TreeN.zero _ _ _ w c (TreeN.lt_succ_self _),?_⟩
  have he : e = omegaSelectedPrimitiveEdge TreeN.zero d.root ([] : R248Word d.b) f := by
    change (omegaSelectedWordNode TreeN.zero a.root w,TreeN.zero) = (d.root,TreeN.zero)
    exact congrArg (fun v : OmegaNode TreeN.zero => (v,TreeN.zero)) hw
  rw [he]
  exact omegaSectorEdgeCut_contains TreeN.zero _ _ _ ([] : R248Word d.b) f (TreeN.zero_lt_succ _)

theorem r251_overlap_symm (a d : OmegaHaarAnchorIndex) (h : R251Overlap a d) : R251Overlap d a := by
  obtain ⟨e,m,n,ha,hd⟩ := h
  exact ⟨e,n,m,hd,ha⟩

theorem r251_overlap_or_disjoint (a d : OmegaHaarAnchorIndex) : R251Overlap a d ∨ R251EdgeDisjoint a d := by
  cases r251_reach_or_not a.root d.root (r248Arity a.b) with
  | inl h => exact Or.inl (r251_overlap_of_reach a d h)
  | inr h =>
    cases r251_reach_or_not d.root a.root (r248Arity d.b) with
    | inl g => exact Or.inl (r251_overlap_symm d a (r251_overlap_of_reach d a g))
    | inr g => exact Or.inr (r251_disjoint_of_no_reach a d h g)

theorem r251_cross_of_reach (a d : OmegaHaarAnchorIndex)
    (h : OmegaSelectedWordReach TreeN.zero a.root (r248Arity a.b) d.root)
    (hlt : TreeN.PathLT a.b d.b) (hna : ¬ OmegaHaarAnchorLE a d) : R251Cross a d := by
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
  cases w with
  | nil =>
    have he : a.root = d.root := hw
    apply False.elim
    apply hna
    refine ⟨TreeN.le_of_lt hlt,?_⟩
    rw [he]
    exact OmegaSelectedWordReach.origin
  | cons x ρ =>
    refine ⟨a.root,a.b,d.b,x,ρ,hlt,?_,?_⟩
    · cases a; rfl
    · exact congrArg (fun v => OmegaHaarAnchorIndex.mk v d.b) hw.symm

theorem r251_crossed_reduction (a d : OmegaHaarAnchorIndex) (ho : R251Overlap a d)
    (ha : ¬ OmegaHaarAnchorLE a d) (hd : ¬ OmegaHaarAnchorLE d a) : R251Cross a d ∨ R251Cross d a := by
  obtain ⟨e,m,n,hm,hn⟩ := ho
  cases r237_edge_overlap_crossed a d e m n hm hn ha hd with
  | inl h => exact Or.inl (r251_cross_of_reach a d h.1 h.2 ha)
  | inr h => exact Or.inr (r251_cross_of_reach d a h.1 h.2 hd)

theorem r251_sector_cases (a d : OmegaHaarAnchorIndex) :
    OmegaHaarAnchorLE a d ∨ OmegaHaarAnchorLE d a ∨ R251EdgeDisjoint a d ∨ R251Cross a d ∨ R251Cross d a := by
  cases r251_anchor_le_or_not a d with
  | inl h => exact Or.inl h
  | inr h =>
    cases r251_anchor_le_or_not d a with
    | inl g => exact Or.inr (Or.inl g)
    | inr g =>
      cases r251_overlap_or_disjoint a d with
      | inl ho => exact Or.inr (Or.inr (Or.inr (r251_crossed_reduction a d ho h g)))
      | inr hd => exact Or.inr (Or.inr (Or.inl hd))

end LocalStar.Rootless
