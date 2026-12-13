import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_ExceptionArithmetic
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def R251Period (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) : Prop :=
  ∀ X : R174Vector p, omegaHaarCompletion_responseIterate p a d n X = X

def R251ExactSix (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) : Prop :=
  R251Period p a d r247Six ∧ ¬ R251Period p a d TreeN.one ∧
  ¬ R251Period p a d (TreeN.succ TreeN.one) ∧ ¬ R251Period p a d r247Three ∧
  ¬ R251Period p a d (TreeN.succ r247Three) ∧ ¬ R251Period p a d (TreeN.succ (TreeN.succ r247Three))

def R251ExceptionalOrdered (a d : OmegaHaarAnchorIndex) : Prop :=
  ∃ (o : OmegaNode TreeN.zero) (x : Child (r248Arity TreeN.zero)) (ρ : R248Word TreeN.zero),
    Word.depth (x::ρ) = TreeN.succ TreeN.one ∧ a = r249Base o TreeN.zero ∧ d = r249Deep o TreeN.zero r250FourN (x::ρ)

def R251Exceptional (a d : OmegaHaarAnchorIndex) : Prop :=
  R251ExceptionalOrdered a d ∨ R251ExceptionalOrdered d a

theorem r251_period_rebase_iff (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) :
    R251Period p a d n ↔ R251Period t a d n := by
  have transfer : ∀ (u v : OmegaNode TreeN.zero), R251Period u a d n → R251Period v a d n := by
    intro u v h X
    have he := congrArg (omegaHaarCompletion_rebase u v) (h (omegaHaarCompletion_rebase v u X))
    calc
      omegaHaarCompletion_responseIterate v a d n X =
        omegaHaarCompletion_rebase u v (omegaHaarCompletion_responseIterate u a d n (omegaHaarCompletion_rebase v u X)) := by
          rw [omegaHaarCompletion_responseIterate_rebase,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
      _ = omegaHaarCompletion_rebase u v (omegaHaarCompletion_rebase v u X) := he
      _ = X := (omegaHaarCompletion_rebase_comp v u v X).trans (omegaHaarCompletion_rebase_id v X)
  exact ⟨transfer p t,transfer t p⟩

theorem r251_period_swap_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (n : TreeN) :
    R251Period p a d n ↔ R251Period p d a n := by
  constructor
  · intro h X
    have he := omegaHaarCompletion_responseIterate_inverse p a d n X
    rw [h X] at he
    exact he
  · intro h X
    have he := omegaHaarCompletion_responseIterate_inverse p d a n X
    rw [h X] at he
    exact he

theorem r251_exact_six_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251ExactSix p a d) : R251ExactSix t a d := by
  refine ⟨(r251_period_rebase_iff p t a d _).mp h.1,?_,?_,?_,?_,?_⟩
  · exact fun he => h.2.1 ((r251_period_rebase_iff p t a d _).mpr he)
  · exact fun he => h.2.2.1 ((r251_period_rebase_iff p t a d _).mpr he)
  · exact fun he => h.2.2.2.1 ((r251_period_rebase_iff p t a d _).mpr he)
  · exact fun he => h.2.2.2.2.1 ((r251_period_rebase_iff p t a d _).mpr he)
  · exact fun he => h.2.2.2.2.2 ((r251_period_rebase_iff p t a d _).mpr he)

theorem r251_exact_six_swap (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251ExactSix p a d) : R251ExactSix p d a := by
  refine ⟨(r251_period_swap_iff p a d _).mp h.1,?_,?_,?_,?_,?_⟩
  · exact fun he => h.2.1 ((r251_period_swap_iff p a d _).mpr he)
  · exact fun he => h.2.2.1 ((r251_period_swap_iff p a d _).mpr he)
  · exact fun he => h.2.2.2.1 ((r251_period_swap_iff p a d _).mpr he)
  · exact fun he => h.2.2.2.2.1 ((r251_period_swap_iff p a d _).mpr he)
  · exact fun he => h.2.2.2.2.2 ((r251_period_swap_iff p a d _).mpr he)

theorem r251_square_of_nested (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) : R251Period p a d (TreeN.succ TreeN.one) := by
  intro X
  exact (omegaHaarCompletion_responseStep_square_fixed_iff p a d X).mpr
    (omegaHaarCompletion_commutator_nested_zero p a d h X)

theorem r251_square_of_disjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251EdgeDisjoint a d) : R251Period p a d (TreeN.succ TreeN.one) := by
  intro X
  exact (omegaHaarCompletion_responseStep_square_fixed_iff p a d X).mpr
    (omegaHaarCompletion_commutator_disjoint_zero p a d X h)

theorem r251_cross_no_square (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251Cross a d) : ¬ R251Period p a d (TreeN.succ TreeN.one) := by
  obtain ⟨o,b,f,x,ρ,hlt,ha,hd⟩ := h
  subst a
  subst d
  intro hp
  have hq := (r251_period_rebase_iff p o (r249Base o b) (r249Deep o b f (x::ρ)) _).mp hp
  exact r250_path_noncommute o b f hlt x ρ
    ((omegaHaarCompletion_responseStep_square_fixed_iff o _ _ _).mp (hq (r249Eta o b (x::ρ))))

theorem r251_square_iff_not_cross (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    R251Period p a d (TreeN.succ TreeN.one) ↔ ¬ (R251Cross a d ∨ R251Cross d a) := by
  constructor
  · intro h hc
    cases hc with
    | inl hc => exact r251_cross_no_square p a d hc h
    | inr hc => exact r251_cross_no_square p d a hc ((r251_period_swap_iff p a d _).mp h)
  · intro h
    rcases r251_sector_cases a d with ha|hd|hd|hc|hc
    · exact r251_square_of_nested p a d ha
    · exact (r251_period_swap_iff p d a _).mp (r251_square_of_nested p d a hd)
    · exact r251_square_of_disjoint p a d hd
    · exact (h (Or.inl hc)).elim
    · exact (h (Or.inr hc)).elim

theorem r251_cross_overlap (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) : R251Overlap a d := by
  obtain ⟨o,b,f,x,ρ,_,ha,hd⟩ := h
  subst a
  subst d
  apply r251_overlap_of_reach
  exact (omegaSelectedWordReach_iff_image TreeN.zero o (r248Arity b) _).mpr ⟨x::ρ,rfl⟩

theorem r251_cross_iff_overlap_incomparable (a d : OmegaHaarAnchorIndex) :
    (R251Cross a d ∨ R251Cross d a) ↔ R251Overlap a d ∧ ¬ OmegaHaarAnchorLE a d ∧ ¬ OmegaHaarAnchorLE d a := by
  constructor
  · intro h
    have hn : ¬ R251Period a.root a d (TreeN.succ TreeN.one) := by
      intro he
      exact (r251_square_iff_not_cross a.root a d).mp he h
    refine ⟨?_,?_,?_⟩
    · exact h.elim (r251_cross_overlap a d) (fun hc => r251_overlap_symm d a (r251_cross_overlap d a hc))
    · exact fun ha => hn (r251_square_of_nested a.root a d ha)
    · exact fun hd => hn ((r251_period_swap_iff a.root d a _).mp (r251_square_of_nested a.root d a hd))
  · rintro ⟨ho,ha,hd⟩
    exact r251_crossed_reduction a d ho ha hd

theorem r251_ordered_cross_cases (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    (R251ExceptionalOrdered a d ∧ R251ExactSix p a d) ∨ (∀ n : TreeN, ¬ R251Period p a d (TreeN.succ n)) := by
  obtain ⟨o,b,f,x,ρ,hlt,ha,hd⟩ := h
  subst a
  subst d
  cases decEqK (r249Lambda b f (Word.depth (x::ρ))) r242QuarterQ with
  | isFalse hl =>
    exact Or.inr (fun n hp => r250_path_no_period o b f hlt x ρ hl n
      ((r251_period_rebase_iff p o _ _ _).mp hp))
  | isTrue hl =>
    have hs : R251ExactSix p (r249Base o b) (r249Deep o b f (x::ρ)) :=
      r251_exact_six_rebase o p _ _ (r250_quarter_exact_six o b f (TreeN.le_of_lt hlt) x ρ hl)
    obtain ⟨hb,hf,hk⟩ := r250_quarter_parameters b f _ hlt (TreeN.zero_lt_succ _) hl
    subst b
    subst f
    exact Or.inl ⟨⟨o,x,ρ,hk,rfl,rfl⟩,hs⟩

theorem r251_cross_cases (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251Cross a d ∨ R251Cross d a) :
    (R251Exceptional a d ∧ R251ExactSix p a d) ∨ (∀ n : TreeN, ¬ R251Period p a d (TreeN.succ n)) := by
  cases h with
  | inl h =>
    cases r251_ordered_cross_cases p a d h with
    | inl he => exact Or.inl ⟨Or.inl he.1,he.2⟩
    | inr hn => exact Or.inr hn
  | inr h =>
    cases r251_ordered_cross_cases p d a h with
    | inl he => exact Or.inl ⟨Or.inr he.1,r251_exact_six_swap p d a he.2⟩
    | inr hn => exact Or.inr (fun n hp => hn n ((r251_period_swap_iff p a d _).mp hp))

theorem r251_all_pair_period_cases (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    R251Period p a d (TreeN.succ TreeN.one) ∨
    (R251Exceptional a d ∧ R251ExactSix p a d) ∨ (∀ n : TreeN, ¬ R251Period p a d (TreeN.succ n)) := by
  rcases r251_sector_cases a d with ha|hd|hd|hc|hc
  · exact Or.inl (r251_square_of_nested p a d ha)
  · exact Or.inl ((r251_period_swap_iff p d a _).mp (r251_square_of_nested p d a hd))
  · exact Or.inl (r251_square_of_disjoint p a d hd)
  · exact Or.inr (r251_cross_cases p a d (Or.inl hc))
  · exact Or.inr (r251_cross_cases p a d (Or.inr hc))


theorem r251_exceptional_ordered_exact_six (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251ExceptionalOrdered a d) : R251ExactSix p a d := by
  obtain ⟨o,x,ρ,hk,ha,hd⟩ := h
  subst a
  subst d
  have hl : r249Lambda TreeN.zero r250FourN (Word.depth (x::ρ)) = r242QuarterQ := by
    rw [hk]
    exact r250_quarter_exception_value
  exact r251_exact_six_rebase o p _ _ (r250_quarter_exact_six o TreeN.zero r250FourN (TreeN.zero_le _) x ρ hl)

theorem r251_exceptional_exact_six (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : R251Exceptional a d) : R251ExactSix p a d := by
  cases h with
  | inl h => exact r251_exceptional_ordered_exact_six p a d h
  | inr h => exact r251_exact_six_swap p d a (r251_exceptional_ordered_exact_six p d a h)

theorem r251_exact_six_iff_exceptional (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    R251ExactSix p a d ↔ R251Exceptional a d := by
  constructor
  · intro hs
    rcases r251_all_pair_period_cases p a d with h2|he|hn
    · exact (hs.2.2.1 h2).elim
    · exact he.1
    · exact (hn (TreeN.succ (TreeN.succ r247Three)) hs.1).elim
  · exact r251_exceptional_exact_six p a d

theorem r251_cross_finite_iff_exceptional (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (hc : R251Cross a d ∨ R251Cross d a) :
    (∃ n : TreeN, R251Period p a d (TreeN.succ n)) ↔ R251Exceptional a d := by
  constructor
  · rintro ⟨n,hn⟩
    cases r251_cross_cases p a d hc with
    | inl he => exact he.1
    | inr he => exact (he n hn).elim
  · intro he
    exact ⟨TreeN.succ (TreeN.succ r247Three),(r251_exceptional_exact_six p a d he).1⟩

theorem r251_self_period (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) : R251Period p a a TreeN.one := by
  intro X
  change omegaHaarCompletion_responseStep p a a X = X
  unfold omegaHaarCompletion_responseStep
  exact omegaHaarCompletion_reflection_involution p a X

theorem r251_commute_iff_not_cross (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    (∀ X : R174Vector p, omegaHaarCompletion_commutator p a d X = omegaHaarCompletion_zero p) ↔
      ¬ (R251Cross a d ∨ R251Cross d a) := by
  constructor
  · intro h
    apply (r251_square_iff_not_cross p a d).mp
    intro X
    exact (omegaHaarCompletion_responseStep_square_fixed_iff p a d X).mpr (h X)
  · intro h X
    exact (omegaHaarCompletion_responseStep_square_fixed_iff p a d X).mp
      ((r251_square_iff_not_cross p a d).mpr h X)

end LocalStar.Rootless
