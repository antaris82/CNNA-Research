import Phase3_0154.ExteriorPacketExample
import Phase3_0158.SharedRecordJointCut
import Phase3_0158.SharedRecordEscapeGeometry
import Phase3_0158.SharedRecordBankShadow

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "e" => p3daBinaryMode
local notation "b0" => TreeN.zero
local notation "ss" => TreeN.succ
local notation "len" => LocalStar.countL
local notation "two" => TreeN.two
local notation "three" => (ss two)
local notation "four" => (ss three)
local notation "Q" => ffAutoDualPrecursor
local notation "M" => ffAutoDualMark
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "L" => (fun o => ffSharedCut o false)
local notation "R" => (fun o => ffSharedCut o true)
local notation "base" => (fun o => r249Base o b0)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def ffGenesisVisibleWords : List W := [[c₀],[c₁],[c₀,c₀],[c₁,c₀]]
def ffGenesisBaseWords : List W := [] :: ffGenesisVisibleWords

private theorem ff_genesis_base_nodup : ffGenesisBaseWords.Nodup := by decide +kernel

private theorem ff_genesis_child_decide (c : Child (r248Arity b0)) : c = c₀ ∨ c = c₁ := by
    rcases r242C_bin_idx c with h | h
    · exact Or.inl (Child.ext h)
    · exact Or.inr (Child.ext h)

private theorem ff_genesis_outside (w : W) (h : w ∉ ffGenesisBaseWords) :
    TreeN.PathLE two (len w) ∧ (ffIncomparable w [c₀] ∨ TreeN.PathLE three (len w)) := by
    cases w with
    | nil => exact (h List.mem_cons_self).elim
    | cons a w =>
        cases w with
        | nil =>
            rcases ff_genesis_child_decide a with rfl | rfl
            · exact (h (by decide)).elim
            · exact (h (by decide)).elim
        | cons b w =>
            cases w with
            | nil =>
                rcases ff_genesis_child_decide b with rfl | rfl
                · rcases ff_genesis_child_decide a with rfl | rfl
                  · exact (h (by decide)).elim
                  · exact (h (by decide)).elim
                · rcases ff_genesis_child_decide a with rfl | rfl
                  · exact ⟨by decide,Or.inl (ff_incomparable_by_reverse _ _ (by decide) (by decide))⟩
                  · exact ⟨by decide,Or.inl (ff_incomparable_by_reverse _ _ (by decide) (by decide))⟩
            | cons c w =>
                change TreeN.PathLE two (three + len w) ∧
                  (ffIncomparable (a :: b :: c :: w) [c₀] ∨ TreeN.PathLE three (three + len w))
                exact ⟨TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self two)) (TreeN.le_add _ _),
                  Or.inr (TreeN.le_add _ _)⟩

theorem ff_genesis_main_bank_base_dark (z : TreeZ) (n : TreeN) :
    P (oZ z) (base (oZ z)) (M z true n) = Z (oZ z) := by
    unfold ffAutoDualMark ffDualMark
    rw [ite_eq_left rfl]
    unfold p3csEmitted
    exact ff_bank_converter_binary_dark _ _

private theorem ff_genesis_zero_read (z : TreeZ) (b : Bool) (w : W)
    (hs : w ≠ [c₁,c₀,c₀,c₀]) :
    B (oZ z) (M z b b0) (e (oZ z) w) = 𝟘 := by
    cases b
    · change B (oZ z) (e (oZ z) [c₁,c₀,c₀,c₀]) (e (oZ z) w) = 𝟘
      exact p3da_binary_mode_orth _ _ _ (Ne.symm hs)
    · calc
        _ = B (oZ z) (M z true b0) (P (oZ z) (base (oZ z)) (e (oZ z) w)) :=
            congrArg (B (oZ z) (M z true b0)) (p3da_binary_mode_fixed (oZ z) w).symm
        _ = B (oZ z) (P (oZ z) (base (oZ z)) (M z true b0)) (e (oZ z) w) :=
            (omegaHaarCompletion_reminimize_selfAdjoint _ _ _ _).symm
        _ = 𝟘 := by rw [ff_genesis_main_bank_base_dark,omegaHaarCompletion_pair_zero_left]

theorem ff_genesis_precursor_outside (z : TreeZ) (b : Bool) (d : TreeN) (w : W)
    (h : w ∉ ffGenesisBaseWords) : B (oZ z) (Q z b (ss d)) (e (oZ z) w) = 𝟘 := by
    obtain ⟨hd,hside⟩ := ff_genesis_outside w h
    obtain ⟨s,hs⟩ := ff_escape_binary_repeat z w hd hside (ss d)
    rw [ff_hist_sample_adjoint,hs]
    have h4 : ffEscapeAdvance (ss d) w ≠ [c₁,c₀,c₀,c₀] := by
      cases d with
      | cons a d =>
          cases a
          intro he
          have hh := congrArg (fun v : W => len v) he
          change len (ffEscapeAdvance (ss (ss d)) w) = four at hh
          have hdeep : TreeN.PathLE (len w + two + two) (len (ffEscapeAdvance (ss (ss d)) w)) := by
            rw [ff_escape_advance_length,TreeN.succ_mul,TreeN.succ_mul,
                ← TreeN.add_assoc (len w) two (two + d * two),
                ← TreeN.add_assoc (len w + two) two (d * two)]
            exact TreeN.le_add _ _
          have hmin := TreeN.add_le_add_right two (TreeN.add_le_add_right two hd)
          have hbad := TreeN.le_trans hmin hdeep
          rw [hh] at hbad
          exact TreeN.not_lt_of_le hbad (TreeN.lt_add_succ four TreeN.one)
      | nil =>
          intro he
          have hh := congrArg (fun v : W => len v) he
          change len (ffEscapeAdvance (ss b0) w) = four at hh
          rw [ff_escape_advance_length] at hh
          change len w + two = two + two at hh
          have hw : len w = two := TreeN.add_right_cancel hh
          cases w with
          | nil => cases hw
          | cons a w =>
            cases w with
            | nil => cases hw
            | cons a' w =>
              cases w with
              | nil =>
                change [a,a',c₀,c₀] = [c₁,c₀,c₀,c₀] at he
                have h₂ := (List.cons.inj (List.cons.inj he).2).1
                subst a'
                apply h
                rcases ff_genesis_child_decide a with rfl | rfl
                · decide
                · decide
              | cons k w =>
                  have hx : TreeN.PathLT two (len (a :: a' :: k :: w)) :=
                    TreeN.lt_of_lt_of_le (TreeN.lt_succ_self two) (TreeN.le_add three (len w))
                  rw [hw] at hx
                  exact TreeN.lt_irrefl _ hx
    have hp := ff_genesis_zero_read z b (ffEscapeAdvance (ss d) w) h4
    cases s
    · exact hp
    · change B (oZ z) (M z b b0) (omegaHaarCompletion_neg (oZ z) (e (oZ z) (ffEscapeAdvance (ss d) w))) = _
      rw [omegaHaarCompletion_pair_neg_right,hp,neg_zero]

def ffGenesisHaarSynthesis (o : N) (f : W → TreeR QStar) : List W → H o
    | [] => Z o
    | w :: l => J o (S o (f w) (e o w)) (ffGenesisHaarSynthesis o f l)

theorem ff_genesis_synthesis_base (o : N) (f : W → TreeR QStar) (l : List W) :
    P o (base o) (ffGenesisHaarSynthesis o f l) = ffGenesisHaarSynthesis o f l := by
    induction l with
    | nil => exact omegaHaarCompletion_reminimize_zero _ _
    | cons w l ih => rw [ffGenesisHaarSynthesis,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,p3da_binary_mode_fixed,ih]

theorem ff_genesis_synthesis_read (o : N) (f : W → TreeR QStar) (l : List W)
    (hl : l.Nodup) (w : W) :
    B o (ffGenesisHaarSynthesis o f l) (e o w) = if w ∈ l then f w else 𝟘 := by
    induction l with
    | nil => rw [ffGenesisHaarSynthesis,omegaHaarCompletion_pair_zero_left,ite_eq_right List.not_mem_nil]
    | cons j l ih =>
        obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
        rw [ffGenesisHaarSynthesis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,ih hl]
        by_cases h : w = j
        · subst j
          rw [p3da_binary_mode_unit,mul_one,ite_eq_right hj,add_zero,ite_eq_left List.mem_cons_self]
        · rw [p3da_binary_mode_orth _ _ _ (Ne.symm h),mul_zero,zero_add]
          simp only [List.mem_cons,h,false_or]

def ffGenesisCoord (z : TreeZ) (i : ffHistorySlot) (w : W) : TreeR QStar :=
    B (oZ z) (ffCutPrecursor z i) (e (oZ z) w)

theorem ff_genesis_base_shadow (z : TreeZ) (i : ffHistorySlot) :
    P (oZ z) (base (oZ z)) (ffCutPrecursor z i) =
      ffGenesisHaarSynthesis (oZ z) (ffGenesisCoord z i) ffGenesisBaseWords := by
    let o := oZ z
    let u := ffCutPrecursor z i
    let y := ffGenesisHaarSynthesis o (ffGenesisCoord z i) ffGenesisBaseWords
    apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
    apply p3da_binary_modes_total o
    · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,ff_genesis_synthesis_base]
    · intro w
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint,
          p3da_binary_mode_fixed,ff_genesis_synthesis_read _ _ _ ff_genesis_base_nodup]
      change ffGenesisCoord z i w + -(if w ∈ ffGenesisBaseWords then ffGenesisCoord z i w else 𝟘) = 𝟘
      by_cases hw : w ∈ ffGenesisBaseWords
      · rw [ite_eq_left hw,add_neg_cancel]
      · rw [ite_eq_right hw,neg_zero,add_zero]
        exact ff_genesis_precursor_outside z i.1 i.2 w hw

def ffGenesisCutSum (o : N) (x : H o) : H o :=
    J o (P o (L o) x) (P o (R o) x)

private theorem ff_genesis_cut_base (o : N) (b : Bool) :
    OmegaHaarAnchorLE (ffSharedCut o b) (base o) := by
    cases b
    · exact p3pf_child_le o b0 [] c₀
    · exact p3pf_child_le o b0 [] c₁

private theorem ff_genesis_cut_sum_base (o : N) (x : H o) :
    ffGenesisCutSum o (P o (base o) x) = ffGenesisCutSum o x := by
    unfold ffGenesisCutSum
    rw [omegaHaarCompletion_reminimize_nested_down o _ _ (ff_genesis_cut_base o false),
        omegaHaarCompletion_reminimize_nested_down o _ _ (ff_genesis_cut_base o true)]

private theorem ff_genesis_cut_sum_root (o : N) (r : TreeR QStar) :
    ffGenesisCutSum o (S o r (e o [])) = Z o := by
    unfold ffGenesisCutSum
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
    have hL : P o (L o) (e o []) = Z o := p3ex_binary_subcut_root_zero o c₀
    have hR : P o (R o) (e o []) = Z o := p3ex_binary_subcut_root_zero o c₁
    rw [hL,hR,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

private theorem ff_genesis_cut_sum_add (o : N) (x y : H o) :
    ffGenesisCutSum o (J o x y) = J o (ffGenesisCutSum o x) (ffGenesisCutSum o y) := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    unfold ffGenesisCutSum
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right]
    rw [add_add_add_comm]

private theorem ff_genesis_cut_sum_scale (o : N) (r : TreeR QStar) (x : H o) :
    ffGenesisCutSum o (S o r x) = S o r (ffGenesisCutSum o x) := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    unfold ffGenesisCutSum
    simp only [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,left_distrib]

private theorem ff_genesis_cut_sum_below (o : N) (x : H o) (b : Bool)
    (hx : P o (ffSharedCut o b) x = x) : ffGenesisCutSum o x = x := by
    unfold ffGenesisCutSum
    cases b
    · have h : P o (R o) x = Z o := calc
        _ = P o (R o) (P o (L o) x) := congrArg (P o (R o)) hx.symm
        _ = _ := omegaHaarCompletion_reminimize_disjoint_zero o _ _ _
          (fun k => (ff_joint_original_disjoint o k).symm)
      rw [hx,h,omegaHaarCompletion_add_zero]
    · have h : P o (L o) x = Z o := calc
        _ = P o (L o) (P o (R o) x) := congrArg (P o (L o)) hx.symm
        _ = _ := omegaHaarCompletion_reminimize_disjoint_zero o _ _ _ (ff_joint_original_disjoint o)
      rw [hx,h,omegaHaarCompletion_zero_add]

private theorem ff_genesis_cut_sum_word (o : N) (w : W) (hw : w ∈ ffGenesisVisibleWords) :
    ffGenesisCutSum o (e o w) = e o w := by
    simp only [ffGenesisVisibleWords,List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ff_genesis_cut_sum_below o _ false (p3da_binary_project_below o [] [c₀])
    · exact ff_genesis_cut_sum_below o _ true (p3da_binary_project_below o [] [c₁])
    · exact ff_genesis_cut_sum_below o _ false (p3da_binary_project_below o [c₀] [c₀])
    · exact ff_genesis_cut_sum_below o _ false (p3da_binary_project_below o [c₁] [c₀])

private theorem ff_genesis_cut_sum_synthesis (o : N) (f : W → TreeR QStar) (l : List W)
    (hl : ∀ w ∈ l, w ∈ ffGenesisVisibleWords) :
    ffGenesisCutSum o (ffGenesisHaarSynthesis o f l) = ffGenesisHaarSynthesis o f l := by
    induction l with
    | nil =>
        unfold ffGenesisHaarSynthesis ffGenesisCutSum
        rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero,
            omegaHaarCompletion_add_zero]
    | cons w l ih =>
        rw [ffGenesisHaarSynthesis,ff_genesis_cut_sum_add,ff_genesis_cut_sum_scale,
            ff_genesis_cut_sum_word o w (hl w List.mem_cons_self),
            ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]

theorem ff_genesis_visible_four (z : TreeZ) (i : ffHistorySlot) :
    ffGenesisCutSum (oZ z) (ffCutPrecursor z i) =
      ffGenesisHaarSynthesis (oZ z) (ffGenesisCoord z i) ffGenesisVisibleWords := by
    rw [← ff_genesis_cut_sum_base,ff_genesis_base_shadow]
    unfold ffGenesisBaseWords
    rw [ffGenesisHaarSynthesis,ff_genesis_cut_sum_add,ff_genesis_cut_sum_root,
        ff_genesis_cut_sum_synthesis _ _ _ (fun _ hw => hw),omegaHaarCompletion_zero_add]

def ffGenesisDot (f g : W → TreeR QStar) : List W → TreeR QStar
    | [] => 𝟘
    | w :: l => f w * g w + ffGenesisDot f g l

private theorem ff_genesis_synthesis_pair (o : N) (f g : W → TreeR QStar) (l : List W)
    (hl : l.Nodup) :
    B o (ffGenesisHaarSynthesis o f l) (ffGenesisHaarSynthesis o g l) = ffGenesisDot f g l := by
    have hm (r : List W) (hr : ∀ w ∈ r, w ∈ l) :
        B o (ffGenesisHaarSynthesis o f r) (ffGenesisHaarSynthesis o g l) = ffGenesisDot f g r := by
      induction r with
      | nil => exact omegaHaarCompletion_pair_zero_left _ _
      | cons w r ih =>
          rw [ffGenesisHaarSynthesis,ffGenesisDot,omegaHaarCompletion_pair_add_left,
              omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm o (e o w),
              ff_genesis_synthesis_read o g l hl w,ite_eq_left (hr _ List.mem_cons_self),
              ih (fun u hu => hr u (List.mem_cons_of_mem _ hu))]
    exact hm l (fun _ h => h)

theorem ff_genesis_gram_four (z : TreeZ) (i j : ffHistorySlot) :
    ffJointGram z i j =
      (if i = j then 𝟙 else 𝟘) + -(ffGenesisDot (ffGenesisCoord z i) (ffGenesisCoord z j) ffGenesisVisibleWords) := by
    let o := oZ z
    let x := ffCutPrecursor z i
    let y := ffCutPrecursor z j
    have hc : B o (ffGenesisCutSum o x) (ffGenesisCutSum o y) =
        B o (P o (L o) x) (P o (L o) y) + B o (P o (R o) x) (P o (R o) y) := by
      have hLR := omegaHaarCompletion_reminimize_disjoint_pair_zero o _ _ x y (ff_joint_original_disjoint o)
      have hRL := omegaHaarCompletion_reminimize_disjoint_pair_zero o _ _ x y
        (fun k => (ff_joint_original_disjoint o k).symm)
      unfold ffGenesisCutSum
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_add_right,hLR,hRL,add_zero,zero_add]
    have hnodup : ffGenesisVisibleWords.Nodup := by decide +kernel
    have hh := ff_genesis_synthesis_pair o (ffGenesisCoord z i) (ffGenesisCoord z j) _ hnodup
    rw [← ff_genesis_visible_four z i,← ff_genesis_visible_four z j,hc] at hh
    rw [ff_joint_gram_actual,← hh,neg_add,← add_assoc]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_precursor_outside
#print axioms LocalStar.Rootless.ff_genesis_synthesis_base
#print axioms LocalStar.Rootless.ff_genesis_synthesis_read
#print axioms LocalStar.Rootless.ff_genesis_base_shadow

#print axioms LocalStar.Rootless.ff_genesis_visible_four
#print axioms LocalStar.Rootless.ff_genesis_gram_four
