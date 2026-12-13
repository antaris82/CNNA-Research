import Phase3_0154.ExteriorPacketExample

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "P" => omegaHaarCompletion_reminimize
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "cut" => fun o w => r249Deep o TreeN.zero TreeN.zero w

def ffPhaseCuts (o : N) (v : W) : List OmegaHaarAnchorIndex :=
    [cut o v,cut o (c₀::v)]

private theorem ff_same_block_fixed (o : N) (v : W) :
    P o (cut o v) (e o v)=e o v :=
    r249_block_below_fixed o TreeN.zero TreeN.zero (TreeN.le_refl _) v []
        (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _)

private theorem ff_child_block_dark (o : N) (v : W) :
    P o (cut o (c₀::v)) (e o v)=Z o := by
    have ha := r249C_ancestor_action_diag o TreeN.zero [] c₀ v _
        (r249_amp_balanced TreeN.zero c₀)
    have hm : OmegaHaarAngleMode o (r249Base o TreeN.zero) (cut o (c₀::v)) 𝟘 (e o v) :=
        ⟨p3da_binary_mode_fixed o v,ha.trans (omegaHaarCompletion_scale_zero o _).symm⟩
    exact r247_mode_zero_Q_zero o _ _ _ hm

theorem ff_phase_at (p o : N) (v : W) :
    p3exRunCuts p (ffPhaseCuts o v) (ffModeAt p o v)=G p (ffModeAt p o v) := by
    have hr : p3exRunCuts o (ffPhaseCuts o v) (e o v)=G o (e o v) := by
      change R o (cut o (c₀::v)) (R o (cut o v) (e o v))=_
      rw [r234_reflection_fixed o _ _ (ff_same_block_fixed o v)]
      exact r234_reflection_zero_mode o _ _ (ff_child_block_dark o v)
    exact (p3ex_run_rebase o p _ _).symm.trans
      ((congrArg (B o p) hr).trans (omegaHaarCompletion_rebase_neg o p _))

private theorem ff_incomp_cut_dark (o : N) (w v s : W) (h : ffIncomparable w v) :
    P o (cut o (appL s v)) (e o w)=Z o := by
    apply r249_block_disjoint_zero o TreeN.zero TreeN.zero (appL s v) w
        (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _)
    intro x hcut hw
    have hv := (omegaSelectedCone_iff_suffix TreeN.zero o v (appL s v)).mpr ⟨s,rfl⟩
    have hx := omegaConfluentCone_trans _ _ _ hv hcut
    rcases omegaSelectedCone_overlap_comparable TreeN.zero o w v x hw hx with hu | hu
    · exact h.1 hu
    · exact h.2 hu

theorem ff_phase_away (p o : N) (w v : W) (h : ffIncomparable w v) :
    p3exRunCuts p (ffPhaseCuts o v) (ffModeAt p o w)=ffModeAt p o w := by
    have hr : p3exRunCuts o (ffPhaseCuts o v) (e o w)=e o w := by
      change R o (cut o (c₀::v)) (R o (cut o v) (e o w))=_
      have h₀ : R o (cut o v) (e o w)=G o (e o w) :=
        r234_reflection_zero_mode o _ _ (ff_incomp_cut_dark o w v [] h)
      have h₁ : R o (cut o (c₀::v)) (e o w)=G o (e o w) :=
        r234_reflection_zero_mode o _ _ (ff_incomp_cut_dark o w v [c₀] h)
      have hn : R o (cut o (c₀::v)) (G o (e o w))=G o (R o (cut o (c₀::v)) (e o w)) :=
        ffRunNeg o [cut o (c₀::v)] (e o w)
      rw [h₀,hn,h₁,r247_neg_neg]
    exact (p3ex_run_rebase o p _ _).symm.trans (congrArg (B o p) hr)

def ffOptionalPhase (o : N) (v : W) (b : Bool) : List OmegaHaarAnchorIndex :=
    if b then ffPhaseCuts o v else []

theorem ff_optional_at (p o : N) (v : W) (b : Bool) :
    p3exRunCuts p (ffOptionalPhase o v b) (ffSigned p b (ffModeAt p o v))=ffModeAt p o v := by
    cases b
    · rfl
    · change p3exRunCuts p (ffPhaseCuts o v) (G p (ffModeAt p o v))=_
      rw [ffRunNeg,ff_phase_at,r247_neg_neg]

theorem ff_optional_away (p o : N) (w v : W) (b : Bool) (x : Bool) (h : ffIncomparable w v) :
    p3exRunCuts p (ffOptionalPhase o v b) (ffSigned p x (ffModeAt p o w))=
        ffSigned p x (ffModeAt p o w) := by
    rw [ffRunSign]
    cases b
    · rfl
    · exact congrArg (ffSigned p x) (ff_phase_away p o w v h)

set_option maxRecDepth 1024 in
theorem ff_example_packet_exact (p o : N) :
    ∃ cuts : List OmegaHaarAnchorIndex, TreeN.PathLE (LocalStar.countL cuts) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))) + (TreeN.succ (TreeN.succ TreeN.two))) ∧
        ∀ rows : List (Bool × TreeR QStar),
          p3exRunCuts p cuts (ffCombination p rows (fun i => ffModeAt p o (ffExampleInput i))) =
          ffCombination p rows (fun i => ffModeAt p o (ffExampleTarget i)) := by
    obtain ⟨b,hb⟩ := ff_route_endpoint p o ffExampleInput ffExampleMoves ff_example_safe false
    obtain ⟨c,hc⟩ := ff_route_endpoint p o ffExampleInput ffExampleMoves ff_example_safe true
    rw [ff_example_final] at hb hc
    let l := ffOptionalPhase o (ffExampleTarget false) b
    let r := ffOptionalPhase o (ffExampleTarget true) c
    refine ⟨ffRouteCuts o ffExampleMoves ++ l ++ r,?_,?_⟩
    · rw [p3ps_count_append,p3ps_count_append,ff_example_count]
      have hL : TreeN.PathLE (LocalStar.countL l) TreeN.two := by
        cases b
        · exact TreeN.zero_le _
        · exact TreeN.le_refl _
      have hR : TreeN.PathLE (LocalStar.countL r) TreeN.two := by
        cases c
        · exact TreeN.zero_le _
        · exact TreeN.le_refl _
      exact TreeN.le_trans (TreeN.add_le_add_right _ (TreeN.add_le_add_left _ hL))
        (TreeN.add_le_add_left _ hR)
    · intro rows
      apply ff_run_combination
      intro i
      have hi : ffIncomparable (ffExampleTarget false) (ffExampleTarget true) :=
        ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel)
      simp only [p3ex_run_append]
      cases i with
      | false =>
        rw [hb]
        change p3exRunCuts p r (p3exRunCuts p (ffOptionalPhase o (ffExampleTarget false) b)
          (ffSigned p b (ffModeAt p o (ffExampleTarget false))))=_
        rw [ff_optional_at]
        exact ff_optional_away p o _ _ c false hi
      | true =>
        rw [hc]
        change p3exRunCuts p (ffOptionalPhase o (ffExampleTarget true) c)
          (p3exRunCuts p (ffOptionalPhase o (ffExampleTarget false) b)
            (ffSigned p c (ffModeAt p o (ffExampleTarget true))))=_
        rw [ff_optional_away p o _ _ b c ⟨hi.2,hi.1⟩,ff_optional_at]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_example_packet_exact
#print axioms LocalStar.Rootless.ff_optional_at
#print axioms LocalStar.Rootless.ff_optional_away
#print axioms LocalStar.Rootless.ff_phase_at
#print axioms LocalStar.Rootless.ff_phase_away
