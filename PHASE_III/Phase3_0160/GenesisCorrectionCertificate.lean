import Phase3_0159.GenesisSilentCorrection
import Phase3_0158.SharedRecordBankDark

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => omegaHaarCompletion_add
local notation "G" => omegaHaarCompletion_neg
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem ff_genesis_project_cut_sum (o : N) (b : Bool) (x : H o) :
    P o (ffSharedCut o b) (ffGenesisCutSum o x) = P o (ffSharedCut o b) x := by
    unfold ffGenesisCutSum
    rw [omegaHaarCompletion_reminimize_add]
    cases b
    · rw [omegaHaarCompletion_reminimize_idem,
          omegaHaarCompletion_reminimize_disjoint_zero o _ _ x (ff_joint_original_disjoint o),
          omegaHaarCompletion_add_zero]
    · rw [omegaHaarCompletion_reminimize_idem,
          omegaHaarCompletion_reminimize_disjoint_zero o _ _ x
              (fun k => (ff_joint_original_disjoint o k).symm),
          omegaHaarCompletion_zero_add]

theorem ff_genesis_correction_dark (o : N) (x y : H o)
    (h : ffGenesisFiniteShadow o y = G o (ffGenesisCutSum o x)) :
    ffBothCutDark o (J o x (ffGenesisCorrectedSilent o y)) := by
    intro b
    change P o (ffSharedCut o b) (J o x (ffGenesisCorrectedSilent o y)) =
        omegaHaarCompletion_zero o
    unfold ffGenesisCorrectedSilent
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        ff_joint_dark_range o y b,omegaHaarCompletion_zero_add,h,
        omegaHaarCompletion_reminimize_neg,ff_genesis_project_cut_sum,
        omegaHaarCompletion_add_neg_cancel]

theorem ff_genesis_correction_realizes_same_history (z : TreeZ) (x y : H (O z))
    (h : ffGenesisFiniteShadow (O z) y = G (O z) (ffGenesisCutSum (O z) x))
    (hSilent : ∀ i, B (O z) (ffCutPrecursor z i) y = 𝟘) :
    let k := J (O z) x (ffGenesisCorrectedSilent (O z) y)
    ffBothCutDark (O z) k ∧
        ∀ i : ffHistorySlot, B (O z) (ffAutoDualMark z i.1 TreeN.zero)
            (ffAutoDualRepeat z (TreeN.succ i.2) k) =
        B (O z) (ffAutoDualMark z i.1 TreeN.zero)
            (ffAutoDualRepeat z (TreeN.succ i.2) x) := by
    dsimp only
    refine ⟨ff_genesis_correction_dark (O z) x y h,?_⟩
    intro i
    rw [← ff_hist_sample_adjoint,← ff_hist_sample_adjoint]
    exact ff_genesis_corrected_entry_unchanged z i x y (hSilent i)

local notation "W" => R248Word TreeN.zero
local notation "M" => ffAutoDualMark
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "V" => ffAutoDualBack
local notation "len" => LocalStar.countL
local notation "four" => (TreeN.succ (TreeN.succ TreeN.two))

private theorem ff_genesis_spine_length_lower (k : TreeN) (w : W) :
    TreeN.PathLE (len w) (len (p3ppSpine k w)) := by
    induction k generalizing w with
    | nil => exact TreeN.le_refl _
    | cons c k ih => exact TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) (ih (c₀ :: w))

private theorem ff_genesis_side_word_length (k : TreeN) :
    TreeN.PathLE four (len (ffDualSideWord (ffAutAge true k))) := by
    have h : ∃ n, ffAutAge true k = TreeN.succ n := by
      cases k
      · exact ⟨TreeN.zero,rfl⟩
      · rename_i c n
        exact ⟨TreeN.succ (ffAutAge true n),rfl⟩
    obtain ⟨n,hn⟩ := h
    rw [hn]
    change TreeN.PathLE four (len (c₁ :: p3ppSpine n [c₀,c₀,c₀]))
    exact TreeN.PathLE.succ_le _ _ (ff_genesis_spine_length_lower n [c₀,c₀,c₀])

private theorem ff_genesis_binary_bank_zero (z : TreeZ) (b : Bool) (k : TreeN) (w : W)
    (hw : TreeN.PathLT (len w) four ∨ ∃ t : W, w = c₀ :: t) :
    B (O z) (e (O z) w) (M z b k) = 𝟘 := by
    cases b
    · change B (O z) (e (O z) w) (e (O z) (ffDualSideWord (ffAutAge true k))) = 𝟘
      apply p3da_binary_mode_orth
      intro h
      rcases hw with hs | ⟨t,ht⟩
      · rw [h] at hs
        exact (TreeN.not_lt_of_le (ff_genesis_side_word_length k)) hs
      · have hb : (c₀ :: t : W) = c₁ :: p3ppSpine (ffAutAge true k) [c₀,c₀] := ht.symm.trans h
        exact (by decide : c₀ ≠ c₁) (List.cons.inj hb).1
    · let o := O z
      let v := e o w
      let m := M z true k
      calc
        _ = B o (P o (r249Base o TreeN.zero) v) m :=
            congrArg (fun u => B o u m) (p3da_binary_mode_fixed o w).symm
        _ = B o v (P o (r249Base o TreeN.zero) m) :=
            omegaHaarCompletion_reminimize_selfAdjoint o _ v m
        _ = 𝟘 := by rw [ff_genesis_main_bank_base_dark,omegaHaarCompletion_pair_zero_right]

theorem ff_genesis_shadow_bank_dark (z : TreeZ) (y : H (O z)) (b : Bool) (k : TreeN) :
    B (O z) (ffGenesisFiniteShadow (O z) y) (M z b k) = 𝟘 := by
    have h (l : List W) (hl : ∀ w ∈ l, TreeN.PathLT (len w) four) :
        B (O z) (ffGenesisHaarSynthesis (O z) (fun w => B (O z) y (e (O z) w)) l) (M z b k) = 𝟘 := by
      induction l with
      | nil => rw [ffGenesisHaarSynthesis,omegaHaarCompletion_pair_zero_left]
      | cons w t ih =>
          rw [ffGenesisHaarSynthesis,omegaHaarCompletion_pair_add_left,
              omegaHaarCompletion_pair_scale_left,
              ff_genesis_binary_bank_zero z b k w (Or.inl (hl w List.mem_cons_self)),
              ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)),mul_zero,add_zero]
    apply h ffGenesisVisibleWords
    intro w hw
    simp only [ffGenesisVisibleWords,List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide

theorem ff_genesis_escape_bank_dark (z : TreeZ) (j : FFGenesisEscape) (b : Bool) (k : TreeN) :
    B (O z) (ffGenesisEscapeProbe z j) (M z b k) = 𝟘 := by
    have hword : TreeN.PathLT (len (ffGenesisEscapeWord j)) four ∨ ∃ t : W, ffGenesisEscapeWord j = c₀ :: t := by
      cases j
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr ⟨[c₀,c₀,c₀],rfl⟩
      · exact Or.inr ⟨[c₀,c₀,c₀],rfl⟩
    let u := e (O z) (ffGenesisEscapeWord j)
    have h (n : TreeN) : B (O z) u (M z b n) = 𝟘 :=
        ff_genesis_binary_bank_zero z b n _ hword
    have hback (n : TreeN) : B (O z) (V z u) (M z b n) = 𝟘 := by
      rw [ff_aut_dual_back_adj,ff_aut_dual_mark_negative_shift,omegaHaarCompletion_pair_neg_right,h,neg_zero]
    cases j
    · exact hback k
    · exact hback k
    · exact hback k
    · change B (O z) (V z (V z u)) (M z b k) = 𝟘
      rw [ff_aut_dual_back_adj,ff_aut_dual_mark_negative_shift,omegaHaarCompletion_pair_neg_right,hback,neg_zero]

theorem ff_genesis_corrected_bank_dark (z : TreeZ) (y : H (O z))
    (h : ∀ b k, B (O z) y (M z b k) = 𝟘) (b : Bool) (k : TreeN) :
    B (O z) (ffGenesisCorrectedSilent (O z) y) (M z b k) = 𝟘 := by
    unfold ffGenesisCorrectedSilent
    rw [omegaHaarCompletion_pair_add_left,ff_joint_dark_preserves_bank_dark z y h,
        ff_genesis_shadow_bank_dark,add_zero]

theorem ff_genesis_corrected_escape_fully_silent (z : TreeZ) (j : FFGenesisEscape) :
    (∀ i, B (O z) (ffCutPrecursor z i)
        (ffGenesisCorrectedSilent (O z) (ffGenesisEscapeProbe z j)) = 𝟘) ∧
    (∀ b k, B (O z) (ffGenesisCorrectedSilent (O z) (ffGenesisEscapeProbe z j)) (M z b k) = 𝟘) :=
    ⟨fun i => ff_genesis_corrected_escape_silent z i j,
     ff_genesis_corrected_bank_dark z (ffGenesisEscapeProbe z j) (ff_genesis_escape_bank_dark z j)⟩

theorem ff_genesis_corrected_full_initial_dark (z : TreeZ) (x y : H (O z))
    (h : ffGenesisFiniteShadow (O z) y = G (O z) (ffGenesisCutSum (O z) x))
    (hx : ∀ b k, B (O z) x (M z b k) = 𝟘)
    (hy : ∀ b k, B (O z) y (M z b k) = 𝟘) :
    let v := J (O z) x (ffGenesisCorrectedSilent (O z) y)
    ffBothCutDark (O z) v ∧ (∀ b k, B (O z) v (M z b k) = 𝟘) := by
    refine ⟨ff_genesis_correction_dark (O z) x y h,?_⟩
    intro b k
    rw [omegaHaarCompletion_pair_add_left,hx,ff_genesis_corrected_bank_dark z y hy,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_project_cut_sum
#print axioms LocalStar.Rootless.ff_genesis_correction_dark
#print axioms LocalStar.Rootless.ff_genesis_correction_realizes_same_history

#print axioms LocalStar.Rootless.ff_genesis_shadow_bank_dark
#print axioms LocalStar.Rootless.ff_genesis_escape_bank_dark
#print axioms LocalStar.Rootless.ff_genesis_corrected_bank_dark
#print axioms LocalStar.Rootless.ff_genesis_corrected_escape_fully_silent

#print axioms LocalStar.Rootless.ff_genesis_corrected_full_initial_dark
