import Phase3_0154.ExteriorComputablePhases

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "R" => omegaHaarCompletion_reflection
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild

theorem ff_no_ancestor_chart (p o : N) (d : TreeN) (w π : W)
    (h : ¬ffStrictAbove w π) :
    ∃ b : Bool, R p (r249Deep o TreeN.zero d π) (ffModeAt p o w) =
        ffSigned p b (ffModeAt p o w) := by
    exact ⟨!ffBelowBool w π,ff_cut_sign_calc p o d w π h⟩

theorem ff_two_incomparable_not_both_active (o : N) (w v π : W)
    (h : ffIncomparable w v) : (¬ffStrictAbove w π) ∨ (¬ffStrictAbove v π) := by
    rcases r249_trichotomy o TreeN.zero π w with h₁ | h₂ | h₃
    · obtain ⟨s,hs⟩ := h₁
      exact Or.inl (ff_depth_no_ancestor _ _ (by
        rw [hs,LocalStar.countL_appL,TreeN.add_comm (LocalStar.countL s) (LocalStar.countL π)]
        exact TreeN.le_add _ _))
    · obtain ⟨s,c,hs⟩ := h₂
      rw [hs]
      exact Or.inr (ff_incomparable_no_ancestor o v w (appL s [c]) ⟨h.2,h.1⟩)
    · apply Or.inl
      intro hw
      obtain ⟨s,c,hs⟩ := hw
      exact h₃ _ ((omegaSelectedCone_iff_suffix TreeN.zero o π π).mpr ⟨[],rfl⟩)
        ((omegaSelectedCone_iff_suffix TreeN.zero o w π).mpr ⟨appL s [c],hs⟩)

theorem ff_pair_entry_obstruction (p o : N) (d : TreeN) (w v π : W)
    (h : ffIncomparable w v) :
    (∃ b : Bool, R p (r249Deep o TreeN.zero d π) (ffModeAt p o w) =
        ffSigned p b (ffModeAt p o w)) ∨
    (∃ b : Bool, R p (r249Deep o TreeN.zero d π) (ffModeAt p o v) =
        ffSigned p b (ffModeAt p o v)) := by
    rcases ff_two_incomparable_not_both_active o w v π h with hw | hv
    · exact Or.inl (ff_no_ancestor_chart p o d w π hw)
    · exact Or.inr (ff_no_ancestor_chart p o d v π hv)

theorem ff_binary_chart_fixed (p o : N) (w : W) :
    omegaHaarCompletion_reminimize p (r249Deep o TreeN.zero TreeN.zero []) (ffModeAt p o w) =
        ffModeAt p o w := by
    unfold ffModeAt
    rw [← omegaHaarCompletion_reminimize_rebase]
    apply congrArg (omegaHaarCompletion_rebase o p)
    have h := r249_block_below_fixed o TreeN.zero TreeN.zero (TreeN.zero_le _) [] w
        (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _)
    change omegaHaarCompletion_reminimize o (r249Deep o TreeN.zero TreeN.zero [])
      (r249Block o TreeN.zero (appL w []) (r249Amplitude TreeN.zero c₀)) =
        r249Block o TreeN.zero (appL w []) (r249Amplitude TreeN.zero c₀) at h
    have hu : ∀ t : W, appL t [] = t := by
        intro t
        induction t with
        | nil => rfl
        | cons a t ih => exact congrArg (List.cons a) ih
    rw [hu] at h
    exact h

theorem ff_pair_not_both_exit (p o : N) (d : TreeN) (w v π : W)
    (h : ffIncomparable w v) :
    ∃ i : Bool,
      let q := r249Deep o TreeN.zero TreeN.zero []
      let y := R p (r249Deep o TreeN.zero d π) (ffModeAt p o (if i then v else w))
      omegaHaarCompletion_reminimize p q y = y := by
    have fixedSigned (u : W) (b : Bool) :
        omegaHaarCompletion_reminimize p (r249Deep o TreeN.zero TreeN.zero [])
          (ffSigned p b (ffModeAt p o u)) = ffSigned p b (ffModeAt p o u) := by
        cases b
        · exact ff_binary_chart_fixed p o u
        · change omegaHaarCompletion_reminimize p (r249Deep o TreeN.zero TreeN.zero []) (omegaHaarCompletion_neg p (ffModeAt p o u)) = omegaHaarCompletion_neg p (ffModeAt p o u)
          rw [omegaHaarCompletion_reminimize_neg,ff_binary_chart_fixed]
    rcases ff_pair_entry_obstruction p o d w v π h with ⟨b,hb⟩ | ⟨b,hb⟩
    · refine ⟨false,?_⟩
      change omegaHaarCompletion_reminimize p _ (R p _ (ffModeAt p o w)) =
        R p _ (ffModeAt p o w)
      rw [hb]
      exact fixedSigned w b
    · refine ⟨true,?_⟩
      change omegaHaarCompletion_reminimize p _ (R p _ (ffModeAt p o v)) =
        R p _ (ffModeAt p o v)
      rw [hb]
      exact fixedSigned v b

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_no_ancestor_chart
#print axioms LocalStar.Rootless.ff_two_incomparable_not_both_active
#print axioms LocalStar.Rootless.ff_pair_entry_obstruction

#print axioms LocalStar.Rootless.ff_binary_chart_fixed
#print axioms LocalStar.Rootless.ff_pair_not_both_exit
