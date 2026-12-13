import Phase3_0103.BinaryBlockReadout
import ConsolidatedR73.HilbertBridges

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize o
local notation "D" => omegaHaarCompletion_difference o
local notation "B" => omegaHaarCompletion_pair o
local notation "Z" => omegaHaarCompletion_zero o
local notation "S" => omegaHaarCompletion_scale o
local notation "e" => p3daBinaryMode o
local notation "d" => r249Deep o TreeN.zero TreeN.zero

def cnnaBinaryOne : Child (r248Arity TreeN.zero) := Child.second (TreeN.lt_succ_self _)

local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def cnnaBinaryShell (w : W) (U : H) : H :=
    D (D (P (d w) U) (P (d (c₀ :: w)) U)) (P (d (c₁ :: w)) U)

local notation "Sh" => cnnaBinaryShell o

private theorem cnnaDeepBelow (u w : W) : OmegaHaarAnchorLE (d (appL u w)) (d w) := by
    refine ⟨TreeN.le_refl _, ?_⟩
    apply (omegaSelectedWordReach_iff_image _ _ _ _).mpr
    exact ⟨u, (omegaSelectedWordNode_appL _ _ u w).symm⟩

private theorem cnnaDeepInBase (w : W) : OmegaHaarAnchorLE (d w) (r249Base o TreeN.zero) := by
    refine ⟨TreeN.le_refl _, ?_⟩
    apply (omegaSelectedWordReach_iff_image _ _ _ _).mpr
    exact ⟨w, rfl⟩

private theorem cnnaDiffZero (U : H) : D U Z = U := by
    apply omegaHaarCompletion_pair_ext o
    intro V
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right, neg_zero, add_zero]

private theorem cnnaChildZero (w : W) (x y : Child (r248Arity TreeN.zero))
    (hxy : x ≠ y) (u : W) :
    P (d (x :: w)) (e (appL u (y :: w))) = Z := by
    apply p3da_binary_project_disjoint
    intro v hv hv'
    apply r249C_sibling_disjoint o TreeN.zero x y w hxy v hv
    have hh := (omegaSelectedCone_iff_suffix TreeN.zero o (y :: w) (appL u (y :: w))).mpr ⟨u,rfl⟩
    exact omegaConfluentCone_trans _ _ _ hh hv'

theorem cnna_binary_shell_at (w : W) : Sh w (e w) = e w := by
    unfold cnnaBinaryShell
    rw [show P (d w) (e w) = e w from p3da_binary_project_below o [] w]
    have h₀ : P (d (c₀ :: w)) (e w) = Z := p3da_binary_project_above o [] c₀ w
    have h₁ : P (d (c₁ :: w)) (e w) = Z := p3da_binary_project_above o [] c₁ w
    rw [h₀, h₁, cnnaDiffZero, cnnaDiffZero]

theorem cnna_binary_shell_off (w v : W) (hn : v ≠ w) : Sh w (e v) = Z := by
    have hbase (u : W) (c : Child (r248Arity TreeN.zero)) :
        P (d w) (e (appL u (c :: w))) = e (appL u (c :: w)) := by
        rw [show appL u (c :: w) = appL (appL u [c]) w from (appL_assoc u [c] w).symm]
        exact p3da_binary_project_below o (appL u [c]) w
    have hz (h : P (d w) (e v) = Z) : Sh w (e v) = Z := by
        have hchild (c : Child (r248Arity TreeN.zero)) : P (d (c :: w)) (e v) = Z := by
            rw [← omegaHaarCompletion_reminimize_nested_down o (d (c :: w)) (d w)
                (cnnaDeepBelow o [c] w), h, omegaHaarCompletion_reminimize_zero]
        unfold cnnaBinaryShell
        rw [h, hchild c₀, hchild c₁, cnnaDiffZero, cnnaDiffZero]
    rcases r249_trichotomy o TreeN.zero w v with ⟨u, hu⟩ | ⟨s,c,hs⟩ | hd
    ·
        rcases r228_word_empty_or_suffix u with he | ⟨l,c,hc⟩
        · exact (hn (hu.trans (congrArg (fun t => appL t w) he))).elim
        ·
            have hv : v = appL l (c :: w) := by rw [hu,hc,appL_assoc]; rfl
            have h01 : c₀ ≠ c₁ := by intro he; cases congrArg Child.idx he
            rcases Child.two_cases c with h₀ | h₁
            ·
                have hcc : c = c₀ := h₀
                rw [hcc] at hv
                rw [hv]
                unfold cnnaBinaryShell
                rw [hbase l c₀, p3da_binary_project_below o l (c₀ :: w), cnnaChildZero o w c₁ c₀ (Ne.symm h01) l,
                    cnnaDiffZero]
                exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl
            ·
                have hcc : c = c₁ := h₁
                rw [hcc] at hv
                rw [hv]
                unfold cnnaBinaryShell
                rw [hbase l c₁, cnnaChildZero o w c₀ c₁ h01 l, cnnaDiffZero, p3da_binary_project_below o l (c₁ :: w)]
                exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl
    · exact hz (hs ▸ p3da_binary_project_above o s c v)
    · exact hz (p3da_binary_project_disjoint o w v hd)

theorem cnna_binary_shell_pair (w : W) (U V : H) :
    B (Sh w U) V = B U (Sh w V) := by
    unfold cnnaBinaryShell
    rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_selfAdjoint]

theorem cnna_binary_shell_fixed (w : W) (U : H) : P (r249Base o TreeN.zero) (Sh w U) = Sh w U := by
    unfold cnnaBinaryShell
    rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_nested_up o _ _ (cnnaDeepInBase o w),
        omegaHaarCompletion_reminimize_nested_up o _ _ (cnnaDeepInBase o (c₀ :: w)),
        omegaHaarCompletion_reminimize_nested_up o _ _ (cnnaDeepInBase o (c₁ :: w))]

theorem cnna_binary_shell_rank_one (w : W) (U : H) : Sh w U = S (B U (e w)) (e w) := by
    apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
    apply p3da_binary_modes_total o
    ·
        rw [omegaHaarCompletion_reminimize_difference, cnna_binary_shell_fixed,
            omegaHaarCompletion_reminimize_scale, p3da_binary_mode_fixed]
    ·
        intro v
        rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_scale_left,
            cnna_binary_shell_pair]
        by_cases h : v = w
        ·
            subst v
            rw [cnna_binary_shell_at, p3da_binary_mode_unit, mul_one, add_neg_cancel]
        ·
            rw [cnna_binary_shell_off o w v h, p3da_binary_mode_orth o w v (Ne.symm h),
                omegaHaarCompletion_pair_zero_right, mul_zero, neg_zero, add_zero]

theorem cnna_binary_shells_exhaust (U : H) (h : ∀ w : W, Sh w U = Z) :
    P (r249Base o TreeN.zero) U = Z := by
    apply p3da_binary_modes_total o
    · exact omegaHaarCompletion_reminimize_idem o _ _
    ·
        intro w
        rw [omegaHaarCompletion_reminimize_selfAdjoint, p3da_binary_mode_fixed,
            ← cnna_binary_shell_at o w, ← cnna_binary_shell_pair]
        rw [h w, omegaHaarCompletion_pair_zero_left]

theorem cnna_binary_shell_rebase (p : OmegaNode TreeN.zero) (w : W) (U : H) :
    let T := omegaHaarCompletion_rebase o p
    let P' := omegaHaarCompletion_reminimize p
    let D' := omegaHaarCompletion_difference p
    D' (D' (P' (d w) (T U)) (P' (d (c₀ :: w)) (T U))) (P' (d (c₁ :: w)) (T U)) =
      omegaHaarCompletion_scale p (omegaHaarCompletion_pair p (T U) (T (e w))) (T (e w)) := by
    dsimp only
    rw [r73_haarPair_rebase, ← omegaHaarCompletion_rebase_scale, ← cnna_binary_shell_rank_one]
    unfold cnnaBinaryShell
    rw [omegaHaarCompletion_rebase_difference, omegaHaarCompletion_rebase_difference,
        omegaHaarCompletion_reminimize_rebase, omegaHaarCompletion_reminimize_rebase,
        omegaHaarCompletion_reminimize_rebase]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.cnna_binary_shell_at
#print axioms LocalStar.Rootless.cnna_binary_shell_off
#print axioms LocalStar.Rootless.cnna_binary_shell_rank_one
#print axioms LocalStar.Rootless.cnna_binary_shells_exhaust
#print axioms LocalStar.Rootless.cnna_binary_shell_rebase

#print axioms LocalStar.Rootless.cnnaBinaryOne
#print axioms LocalStar.Rootless.cnnaBinaryShell
#print axioms LocalStar.Rootless.cnna_binary_shell_pair
#print axioms LocalStar.Rootless.cnna_binary_shell_fixed
