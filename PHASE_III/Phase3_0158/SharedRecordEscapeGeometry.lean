import Phase3_0154.SharedRecordAutonomousDualInlet
import Phase3_0152.PrimitiveWordSupport

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "R" => omegaHaarCompletion_reflection
local notation "e" => p3daBinaryMode
local notation "lch" => p3daBinaryChild
local notation "emit" => ([lch,lch] : W)
local notation "ss" => TreeN.succ
local notation "len" => LocalStar.countL
local notation "two" => TreeN.two
local notation "three" => (ss two)
local notation "four" => (ss three)
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "base" => (fun o => r249Base o TreeN.zero)
local notation "d2" => TreeN.two
local notation "d4" => ss (ss d2)
local notation "q" => (fun k : TreeN => p3ppSpine k emit)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def ffEscapeSpine (z : TreeZ) (k : TreeN) : H (oZ z) := e (oZ z) (q k)

theorem ff_escape_spine_translate (z : TreeZ) (k : TreeN) :
    U (oZ z) (ffEscapeSpine z k) = ffEscapeSpine z (ss k) := by
  apply p3cs_mode_transport
  change omegaTranslate TreeN.zero (-(-TreeZ.oneZ))
    (omegaSelectedWordNode TreeN.zero (oZ z) (p3ppSpine k emit)) =
    omegaSelectedWordNode TreeN.zero (oZ z) (p3ppSpine (ss k) emit)
  obtain ⟨m,hm⟩ := p3cs_spine_root (oZ z) k emit ((z+TreeZ.oneZ)+TreeZ.oneZ) rfl
  rw [neg_neg,p3cs_spine_succ,omegaSelectedWordNode_cons,hm]
  rfl

theorem ff_escape_spine_capture (z : TreeZ) (k : TreeN) :
    ffSharedCapture z (ffEscapeSpine z k) = ffEscapeSpine z (ss k) := by
  unfold ffSharedCapture
  rw [ff_escape_spine_translate]
  exact ff_dual_converter_passes_binary _ _ _ (Ne.symm (p3cs_spine_ne _ _))

theorem ff_escape_spine_channel_step (z : TreeZ) (k : TreeN) :
    p3csStep z (ffEscapeSpine z k) = ffEscapeSpine z (ss k) := by
  unfold p3csStep
  have hw : p3csW (oZ z) emit (ffEscapeSpine z k) = ffEscapeSpine z k := by
    exact p3cs_W_packet (oZ z) emit (q k) _ (p3pp_seed_packet (oZ z) d2 _)
      (omegaHaarAnchorLE_trans _ _ _ (p3pp_spine_le (oZ z) d2 k emit)
        ⟨TreeN.le_add d2 d2,.origin⟩)
  rw [hw,ff_escape_spine_translate]
  exact ff_dual_converter_passes_binary _ _ _ (Ne.symm (p3cs_spine_ne _ _))

theorem ff_escape_spine_actual_step (z : TreeZ) (k : TreeN) :
    ffAutoDual z (ffEscapeSpine z (ss k)) = G (oZ z) (ffEscapeSpine z (ss (ss (ss k)))) := by
  unfold ffAutoDual ffAutoDualCorrectedCapture
  have ht :
      R (oZ z) (base (oZ z))
        (p3exRunCuts (oZ z) (ffDualRoute (oZ z))
          (p3exActualWord (oZ z) ffSharedWord (ffEscapeSpine z (ss k)))) =
        G (oZ z) (ffEscapeSpine z (ss k)) := by
    exact ff_aut_dual_route_tail (oZ z) (q (ss k))
      (fun d => p3pp_spine_le (oZ z) d k [lch,lch,lch]) _ (p3pp_seed_packet (oZ z) d2 _)
  rw [ht]
  have hn (x : H (oZ z)) : ffSharedCapture z (G (oZ z) x) = G (oZ z) (ffSharedCapture z x) :=
    ff_dual_capture_sign z true x
  rw [hn,ff_escape_spine_capture]
  have hneg (x : H (oZ z)) : G (oZ z) x = omegaHaarCompletion_scale (oZ z) (-𝟙) x := by
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
  rw [hneg,p3ca_step_scale,ff_escape_spine_channel_step,← hneg]

def ffEscapeNext (w : W) : W := w ++ [lch]

theorem ff_escape_next_count (w : W) : len (ffEscapeNext w) = len w + TreeN.one := by
  exact p3ps_count_append w [lch]

private theorem ff_escape_next_root (z : TreeZ) (w : W) :
    omegaTranslate TreeN.zero TreeZ.oneZ (omegaSelectedWordNode TreeN.zero (oZ z) w) =
      omegaSelectedWordNode TreeN.zero (oZ z) (ffEscapeNext w) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact p3cs_child_translate (oZ z) TreeZ.oneZ w (ffEscapeNext w) ih a

theorem ff_escape_binary_translate (z : TreeZ) (w : W) :
    U (oZ z) (e (oZ z) w) = e (oZ z) (ffEscapeNext w) := by
  apply p3cs_mode_transport
  rw [neg_neg]
  exact ff_escape_next_root z w

private theorem ff_escape_capture_signed (z : TreeZ) (w : W) (hw : TreeN.PathLE two (len w)) :
    ffSharedCapture z (e (oZ z) w) = e (oZ z) (ffEscapeNext w) := by
  unfold ffSharedCapture
  rw [ff_escape_binary_translate]
  apply ff_dual_converter_passes_binary
  intro h
  have hh := congrArg (fun v : W => len v) h
  change len (ffEscapeNext w) = two at hh
  rw [ff_escape_next_count] at hh
  have ht := TreeN.add_le_add_right TreeN.one hw
  rw [hh] at ht
  exact TreeN.not_lt_of_le ht (TreeN.lt_succ_self two)

private theorem ff_escape_shallow_gate (o : N) (w : W) (hw : TreeN.PathLE two (len w)) :
    ∃ b : Bool, p3csW o emit (e o w) = ffSigned o b (e o w) := by
  let a := cut o d4 emit
  change ∃ b : Bool, p3exRunCuts o [a,base o,a,base o,a] (e o w) = ffSigned o b (e o w)
  apply ff_signed_word
  intro x hx
  have ha : ∃ b : Bool, R o a (e o w) = ffSigned o b (e o w) := by
    rcases ff_no_ancestor_reflect o TreeN.zero d4 (TreeN.zero_le _) w emit
      (r249Amplitude TreeN.zero lch) (r249_amp_balanced _ _) (ff_depth_no_ancestor w emit hw) with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hp : ∃ b : Bool, R o (base o) (e o w) = ffSigned o b (e o w) :=
    ⟨false,r234_reflection_fixed o _ _ (p3da_binary_mode_fixed o w)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h
  · exact h ▸ ha
  · exact h ▸ hp
  · exact h ▸ ha
  · exact h ▸ hp
  · exact h ▸ ha

private theorem ff_escape_before_transport (z : TreeZ) (w : W) (hw : TreeN.PathLE two (len w))
    (hleft : ffIncomparable w [lch] ∨ TreeN.PathLE three (len w)) :
    ∃ b : Bool, R (oZ z) (base (oZ z))
      (p3exRunCuts (oZ z) (ffDualRoute (oZ z)) (p3exActualWord (oZ z) ffSharedWord (e (oZ z) w))) =
      ffSigned (oZ z) b (e (oZ z) w) := by
  let o := oZ z
  have hn : ffIncomparable w [lch] ∨ TreeN.PathLE (len ([lch] : W) + two) (len w) := hleft
  obtain ⟨s₁,h₁⟩ := ff_word_spectator o o [] w ffSharedWord (Or.inr hw)
  obtain ⟨s₂,h₂⟩ := ff_word_spectator o o [lch] w CNNAExterior.descentRight hn
  obtain ⟨s₃,h₃⟩ := ff_word_spectator o o [] w CNNAExterior.word.reverse (Or.inr hw)
  simp only [ffModeAt,omegaHaarCompletion_rebase_id,omegaSelectedWordNode_nil,List.map_reverse] at h₁ h₂ h₃
  have hp : R o (base o) (e o w) = e o w :=
    r234_reflection_fixed o _ _ (p3da_binary_mode_fixed o w)
  unfold ffDualRoute ffHopCuts
  simp only [ite_true,p3ex_actual_word_existing,p3ex_run_append]
  change ∃ b : Bool, R o (base o)
    (p3exRunCuts o (CNNAExterior.word.map (p3exCut o)).reverse
      (p3exRunCuts o (CNNAExterior.descentRight.map (p3exCut (p3exLeft o)))
        (p3exRunCuts o (ffSharedWord.map (p3exCut o)) (e o w)))) = _
  change p3exRunCuts o (CNNAExterior.descentRight.map (p3exCut (p3exLeft o))) (e o w) =
    ffSigned o s₂ (e o w) at h₂
  rw [h₁,ffRunSign,h₂,ffRunSign,ffRunSign,h₃]
  rw [ffSignCompose,ffSignCompose]
  have hr (b : Bool) : R o (base o) (ffSigned o b (e o w)) = ffSigned o b (e o w) := by
    cases b
    · exact hp
    · change R o (base o) (G o (e o w)) = G o (e o w)
      rw [show R o (base o) (G o (e o w)) = G o (R o (base o) (e o w)) from ffRunNeg o [base o] (e o w),hp]
  rw [hr]
  exact ⟨_,rfl⟩

theorem ff_escape_binary_step_of_incomparable_or_deep (z : TreeZ) (w : W) (hw : TreeN.PathLE two (len w))
    (hleft : ffIncomparable w [lch] ∨ TreeN.PathLE three (len w)) :
    ∃ b : Bool, ffAutoDual z (e (oZ z) w) =
      ffSigned (oZ z) b (e (oZ z) (ffEscapeNext (ffEscapeNext w))) := by
  unfold ffAutoDual ffAutoDualCorrectedCapture
  obtain ⟨s,hs⟩ := ff_escape_before_transport z w hw hleft
  rw [hs,ff_dual_capture_sign,ff_escape_capture_signed z w hw]
  have hd : TreeN.PathLE two (len (ffEscapeNext w)) := by
    rw [ff_escape_next_count]
    exact TreeN.le_trans hw (TreeN.le_add _ _)
  have hneg (x : H (oZ z)) : G (oZ z) x = omegaHaarCompletion_scale (oZ z) (-𝟙) x := by
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro v
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
  have hsign (b : Bool) (x : H (oZ z)) :
      p3csStep z (ffSigned (oZ z) b x) = ffSigned (oZ z) b (p3csStep z x) := by
    cases b
    · rfl
    · change p3csStep z (G (oZ z) x) = G (oZ z) (p3csStep z x)
      rw [hneg x,p3ca_step_scale,← hneg]
  rw [hsign]
  obtain ⟨r,hr⟩ := ff_escape_shallow_gate (oZ z) (ffEscapeNext w) hd
  unfold p3csStep
  rw [hr]
  have hu (b : Bool) (x : H (oZ z)) : U (oZ z) (ffSigned (oZ z) b x) = ffSigned (oZ z) b (U (oZ z) x) := by
    cases b
    · rfl
    · change U (oZ z) (G (oZ z) x) = G (oZ z) (U (oZ z) x)
      rw [hneg x,p3sel_transport_scale,← hneg]
  rw [hu,ff_escape_binary_translate]
  have hp : p3cvT (oZ z) emit (e (oZ z) (ffEscapeNext (ffEscapeNext w))) =
      e (oZ z) (ffEscapeNext (ffEscapeNext w)) := by
    apply ff_dual_converter_passes_binary
    intro h
    have hh := congrArg (fun v : W => len v) h
    change len (ffEscapeNext (ffEscapeNext w)) = two at hh
    rw [ff_escape_next_count] at hh
    have ht := TreeN.add_le_add_right TreeN.one hd
    rw [hh] at ht
    exact TreeN.not_lt_of_le ht (TreeN.lt_succ_self two)
  have hf (b : Bool) : p3cvT (oZ z) emit
      (ffSigned (oZ z) b (e (oZ z) (ffEscapeNext (ffEscapeNext w)))) =
      ffSigned (oZ z) b (e (oZ z) (ffEscapeNext (ffEscapeNext w))) := by
    cases b
    · exact hp
    · let o := oZ z
      have hEval (cuts : List OmegaHaarAnchorIndex) (x : H o) :
          p3cvEval o cuts (G o x) = G o (p3cvEval o cuts x) := by
        induction cuts with
        | nil => rfl
        | cons a cuts ih =>
            change R o a (p3cvEval o cuts (G o x)) = G o (R o a (p3cvEval o cuts x))
            rw [ih]
            exact ffRunNeg o [a] _
      let x : H o := e o (ffEscapeNext (ffEscapeNext w))
      change p3cvT o emit (G o x) = G o x
      calc
        _ = p3cvEval o (p3cvLetters o emit) (G o x) := (p3cv_eval_converter o emit _).symm
        _ = G o (p3cvEval o (p3cvLetters o emit) x) := hEval _ _
        _ = G o x := congrArg (G o) ((p3cv_eval_converter o emit x).trans hp)
  rw [hf,ffSignCompose]
  exact ⟨_,rfl⟩

theorem ff_escape_deep_binary_step (z : TreeZ) (w : W) (hw : TreeN.PathLE three (len w)) :
    ∃ b : Bool, ffAutoDual z (e (oZ z) w) =
      ffSigned (oZ z) b (e (oZ z) (ffEscapeNext (ffEscapeNext w))) :=
  ff_escape_binary_step_of_incomparable_or_deep z w (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self two)) hw) (Or.inr hw)

def ffEscapeAdvance : TreeN → W → W
  | [], w => w
  | _::n, w => ffEscapeNext (ffEscapeNext (ffEscapeAdvance n w))

theorem ff_escape_advance_length (n : TreeN) (w : W) :
    len (ffEscapeAdvance n w) = len w + n * two := by
  induction n with
  | nil => change len w = len w + TreeN.zero; exact (TreeN.add_zero _).symm
  | cons c n ih =>
      cases c
      change len (ffEscapeNext (ffEscapeNext (ffEscapeAdvance n w))) = len w + ss n * two
      rw [ff_escape_next_count,ff_escape_next_count,ih,TreeN.succ_mul,
          TreeN.add_assoc (len w + n * two) TreeN.one TreeN.one]
      change len w + n * two + two = len w + (two + n * two)
      rw [TreeN.add_assoc (len w) (n * two) two,TreeN.add_comm (n * two) two]

theorem ff_escape_advance_depth (n : TreeN) (w : W) :
    TreeN.PathLE (len w) (len (ffEscapeAdvance n w)) := by
  rw [ff_escape_advance_length]
  exact TreeN.le_add _ _

theorem ff_escape_advance_succ_depth (n : TreeN) (w : W) :
    TreeN.PathLE (len w + two) (len (ffEscapeAdvance (ss n) w)) := by
  rw [ff_escape_advance_length,TreeN.succ_mul,← TreeN.add_assoc (len w) two (n * two)]
  exact TreeN.le_add _ _

theorem ff_escape_actual_sign (z : TreeZ) (b : Bool) (x : H (oZ z)) :
    ffAutoDual z (ffSigned (oZ z) b x) = ffSigned (oZ z) b (ffAutoDual z x) := by
  cases b
  · rfl
  · change ffAutoDual z (G (oZ z) x) = G (oZ z) (ffAutoDual z x)
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro w
    rw [← ff_aut_dual_back_adj, omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_neg_right,ff_aut_dual_back_adj]

theorem ff_escape_binary_repeat (z : TreeZ) (w : W) (hw : TreeN.PathLE two (len w))
    (hleft : ffIncomparable w [lch] ∨ TreeN.PathLE three (len w)) (n : TreeN) :
    ∃ b : Bool, ffAutoDualRepeat z n (e (oZ z) w) =
      ffSigned (oZ z) b (e (oZ z) (ffEscapeAdvance n w)) := by
  induction n with
  | nil => exact ⟨false,rfl⟩
  | cons _ n ih =>
      obtain ⟨b,hb⟩ := ih
      have hd : TreeN.PathLE two (len (ffEscapeAdvance n w)) := TreeN.le_trans hw (ff_escape_advance_depth n w)
      have hl : ffIncomparable (ffEscapeAdvance n w) [lch] ∨ TreeN.PathLE three (len (ffEscapeAdvance n w)) := by
        cases n with
        | nil => exact hleft
        | cons a n =>
            right
            cases a
            exact TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self three))
              (TreeN.le_trans (TreeN.add_le_add_right two hw) (ff_escape_advance_succ_depth n w))
      obtain ⟨c,hc⟩ := ff_escape_binary_step_of_incomparable_or_deep z _ hd hl
      change ∃ v, ffAutoDual z (ffAutoDualRepeat z n (e (oZ z) w)) =
        ffSigned (oZ z) v (e (oZ z) (ffEscapeNext (ffEscapeNext (ffEscapeAdvance n w))))
      rw [hb,ff_escape_actual_sign,hc,ffSignCompose]
      exact ⟨_,rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_escape_spine_translate
#print axioms LocalStar.Rootless.ff_escape_spine_capture
#print axioms LocalStar.Rootless.ff_escape_spine_channel_step
#print axioms LocalStar.Rootless.ff_escape_spine_actual_step
#print axioms LocalStar.Rootless.ff_escape_binary_translate
#print axioms LocalStar.Rootless.ff_escape_deep_binary_step
#print axioms LocalStar.Rootless.ff_escape_binary_step_of_incomparable_or_deep
#print axioms LocalStar.Rootless.ff_escape_advance_length
#print axioms LocalStar.Rootless.ff_escape_actual_sign
#print axioms LocalStar.Rootless.ff_escape_binary_repeat
