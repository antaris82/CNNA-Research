import Phase3_0160.GenesisCorrectionCertificate

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "D" => ffJointDark
local notation "F" => ffGenesisFiniteShadow
local notation "K" => ffGenesisCorrectedSilent
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

private theorem ff_genesis_visible_mode_in_cut (o : N) (w : W) (hw : w ∈ ffGenesisVisibleWords) :
    ∃ b : Bool, P o (ffSharedCut o b) (e o w) = e o w := by
    simp only [ffGenesisVisibleWords,List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨false,p3da_binary_project_below o [] [c₀]⟩
    · exact ⟨true,p3da_binary_project_below o [] [c₁]⟩
    · exact ⟨false,p3da_binary_project_below o [c₀] [c₀]⟩
    · exact ⟨false,p3da_binary_project_below o [c₁] [c₀]⟩

private theorem ff_genesis_synthesis_coeff_congr (o : N) (f g : W → TreeR QStar) (l : List W)
    (h : ∀ w ∈ l, f w = g w) : ffGenesisHaarSynthesis o f l = ffGenesisHaarSynthesis o g l := by
    induction l with
    | nil => rfl
    | cons w l ih =>
        rw [ffGenesisHaarSynthesis,ffGenesisHaarSynthesis,h w List.mem_cons_self,
            ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem ff_genesis_zero_synthesis (o : N) (l : List W) :
    ffGenesisHaarSynthesis o (fun _ => 𝟘) l = Z o := by
    induction l with
    | nil => rfl
    | cons w l ih =>
        rw [ffGenesisHaarSynthesis,omegaHaarCompletion_scale_zero,ih,omegaHaarCompletion_add_zero]

theorem ff_genesis_shadow_dark_zero (o : N) (x : H o) (hx : ffBothCutDark o x) : F o x = Z o := by
    unfold ffGenesisFiniteShadow
    rw [ff_genesis_synthesis_coeff_congr o (fun w => B o x (e o w)) (fun _ => 𝟘) ffGenesisVisibleWords,
        ff_genesis_zero_synthesis]
    intro w hw
    obtain ⟨b,hb⟩ := ff_genesis_visible_mode_in_cut o w hw
    calc
        B o x (e o w) = B o x (P o (ffSharedCut o b) (e o w)) := congrArg (B o x) hb.symm
        _ = B o (P o (ffSharedCut o b) x) (e o w) := (omegaHaarCompletion_reminimize_selfAdjoint o _ x _).symm
        _ = 𝟘 := by rw [hx b,omegaHaarCompletion_pair_zero_left]

theorem ff_genesis_shadow_idem (o : N) (x : H o) : F o (F o x) = F o x := by
    change ffGenesisHaarSynthesis o (fun w => B o (F o x) (e o w)) ffGenesisVisibleWords =
        ffGenesisHaarSynthesis o (fun w => B o x (e o w)) ffGenesisVisibleWords
    apply ff_genesis_synthesis_coeff_congr
    intro w hw
    unfold ffGenesisFiniteShadow
    rw [ff_genesis_synthesis_read o _ _ (by decide : ffGenesisVisibleWords.Nodup),ite_eq_left hw]

theorem ff_genesis_shadow_dark_cross (o : N) (x : H o) : D o (F o x) = Z o := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [← ff_joint_dark_adjoint,ff_genesis_finite_shadow_adjoint,
        ff_genesis_shadow_dark_zero o _ (ff_joint_dark_range o w),
        omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

private theorem ff_genesis_dark_add (o : N) (x y : H o) : D o (J o x y) = J o (D o x) (D o y) := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [← ff_joint_dark_adjoint,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        ff_joint_dark_adjoint,ff_joint_dark_adjoint]

private theorem ff_genesis_shadow_add (o : N) (x y : H o) : F o (J o x y) = J o (F o x) (F o y) := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [ff_genesis_finite_shadow_adjoint,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        ← ff_genesis_finite_shadow_adjoint,← ff_genesis_finite_shadow_adjoint]

theorem ff_genesis_corrected_adjoint (o : N) (x y : H o) : B o (K o x) y = B o x (K o y) := by
    unfold ffGenesisCorrectedSilent
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        ff_joint_dark_adjoint,← ff_genesis_finite_shadow_adjoint]

theorem ff_genesis_corrected_idem (o : N) (x : H o) : K o (K o x) = K o x := by
    unfold ffGenesisCorrectedSilent
    rw [ff_genesis_dark_add,ff_genesis_shadow_add,ff_joint_dark_fixed o _ (ff_joint_dark_range o x),
        ff_genesis_shadow_dark_cross,ff_genesis_shadow_dark_zero o _ (ff_joint_dark_range o x),
        ff_genesis_shadow_idem,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem ff_genesis_corrected_contraction (o : N) (x : H o) : B o (K o x) (K o x) ≤ B o x x := by
    let y := K o x
    have hy : B o x y = B o y y := by
        change B o x (K o x) = B o (K o x) (K o x)
        exact ((ff_genesis_corrected_adjoint o x (K o x)).trans
            (congrArg (B o x) (ff_genesis_corrected_idem o x))).symm
    have hp := omegaHaarCompletion_pair_nonneg o (omegaHaarCompletion_difference o x y)
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm o y x,
        hy,add_neg_cancel,neg_zero,add_zero] at hp
    have h := TreeR.add_le_add_right (B o y y) hp
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_shadow_dark_zero
#print axioms LocalStar.Rootless.ff_genesis_shadow_idem
#print axioms LocalStar.Rootless.ff_genesis_shadow_dark_cross
#print axioms LocalStar.Rootless.ff_genesis_corrected_adjoint
#print axioms LocalStar.Rootless.ff_genesis_corrected_idem
#print axioms LocalStar.Rootless.ff_genesis_corrected_contraction
