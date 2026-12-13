import Phase3_0154.SharedRecordAutonomous

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "lch" => p3daBinaryChild
local notation "ss" => TreeN.succ
local notation "A" => ffAutonomousStep
local notation "T" => ffAutRepeat

def ffAutBack (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    let o := oZ z
    let x := p3caBack z x
    let x := p3cvEval o (p3cvLetters o [lch,lch]).reverse x
    let x := p3cvEval o (p3cvLetters o [lch,lch,lch]).reverse x
    let x := p3selTransport (-(-TreeZ.oneZ)) o x
    let x := p3exRunCuts o (ffCaptureRoute o).reverse x
    p3exRunCuts o (ffSharedWord.map (p3exCut o)).reverse x

theorem ff_aut_back_right (z : TreeZ) (x : H (oZ z)) : A z (ffAutBack z x) = x := by
    unfold ffAutonomousStep ffCaptureTwo ffAutBack
    dsimp only
    rw [p3ex_actual_word_existing]
    have hr (w : List OmegaHaarAnchorIndex) (v : H (oZ z)) :
        p3exRunCuts (oZ z) w (p3exRunCuts (oZ z) w.reverse v) = v := by
        have h := ff_run_inverse (oZ z) w.reverse v
        rwa [List.reverse_reverse] at h
    unfold p3exRunCuts at hr ⊢; rw [hr,hr,p3sel_transport_right_inverse,← p3cv_eval_converter (oZ z) [lch,lch,lch],p3ca_eval_reverse,
        ← p3cv_eval_converter (oZ z) [lch,lch],p3ca_eval_reverse,p3ca_step_back]

theorem ff_aut_back_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutBack z x) (ffAutBack z y) = B (oZ z) x y := by
    rw [← ff_autonomous_pair,ff_aut_back_right,ff_aut_back_right]

theorem ff_aut_back_adj (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutBack z x) y = B (oZ z) x (A z y) := by
    rw [← ff_autonomous_pair,ff_aut_back_right]

def ffAutMark (z : TreeZ) (b : Bool) (n : TreeN) : H (oZ z) :=
    p3csEmitted z (ffAutAge b n)

theorem ff_aut_mark_shift (z : TreeZ) (b : Bool) (n : TreeN) :
    A z (ffAutMark z b n) = ffAutMark z b (ss n) := by
    unfold ffAutMark
    have hh : ∃ k, ffAutAge b n = ss k := by
        cases n with
        | nil => exact ⟨ffCaptureSlot b,rfl⟩
        | cons a n => exact ⟨ss (ffAutAge b n),rfl⟩
    obtain ⟨k,hk⟩ := hh
    change A z (p3csEmitted z (ffAutAge b n)) = p3csEmitted z (ss (ss (ffAutAge b n)))
    rw [hk,ff_autonomous_shift]

theorem ff_aut_mouth_later_orth (z : TreeZ) (a b : Bool) (n : TreeN) :
    B (oZ z) (ffAutMark z a TreeN.zero) (ffAutMark z b (ss n)) = 𝟘 := by
    apply p3cs_emitted_orthogonal
    intro h
    obtain ⟨k,hk⟩ : ∃ k, ffAutAge b n = ss k := by
        cases n with
        | nil => exact ⟨ffCaptureSlot b,rfl⟩
        | cons c n => exact ⟨ss (ffAutAge b n),rfl⟩
    change ffAutAge a TreeN.zero = ss (ss (ffAutAge b n)) at h
    rw [hk] at h
    cases a with
    | false =>
        change TreeN.two = ss (ss (ss k)) at h
        cases h
    | true =>
        change TreeN.one = ss (ss (ss k)) at h
        cases h

def ffAutPrecursor (z : TreeZ) (b : Bool) : TreeN → H (oZ z)
    | [] => ffAutMark z b TreeN.zero
    | _::n => ffAutBack z (ffAutPrecursor z b n)

theorem ff_aut_precursor_cancel (z : TreeZ) (b : Bool) (n : TreeN) :
    A z (ffAutPrecursor z b (ss n)) = ffAutPrecursor z b n :=
    ff_aut_back_right z _

theorem ff_aut_precursor_unit (z : TreeZ) (b : Bool) (n : TreeN) :
    B (oZ z) (ffAutPrecursor z b n) (ffAutPrecursor z b n) = 𝟙 := by
    induction n with
    | nil =>
        rw [ffAutPrecursor,ffAutMark]
        exact p3cs_emitted_unit z (ffAutAge b TreeN.zero)
    | cons a n ih =>
        change B (oZ z) (ffAutBack z (ffAutPrecursor z b n)) (ffAutBack z (ffAutPrecursor z b n)) = _
        rw [ff_aut_back_pair,ih]

theorem ff_aut_precursor_dark (z : TreeZ) (a b : Bool) (d k : TreeN) :
    B (oZ z) (ffAutPrecursor z a (ss d)) (ffAutMark z b k) = 𝟘 := by
    induction d generalizing k with
    | nil =>
        change B (oZ z) (ffAutBack z (ffAutMark z a TreeN.zero)) (ffAutMark z b k) = _
        rw [ff_aut_back_adj,ff_aut_mark_shift]
        exact ff_aut_mouth_later_orth z a b k
    | cons c d ih =>
        cases c
        change B (oZ z) (ffAutBack z (ffAutPrecursor z a (ss d))) (ffAutMark z b k) = _
        rw [ff_aut_back_adj,ff_aut_mark_shift]
        exact ih (ss k)

theorem ff_aut_repeat_head (z : TreeZ) (n : TreeN) (x : H (oZ z)) :
    T z n (A z x) = A z (T z n x) := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        exact congrArg (A z) ih

theorem ff_aut_delay_exact (z : TreeZ) (b : Bool) (n d : TreeN) :
    T z n (ffAutPrecursor z b (n+d)) = ffAutPrecursor z b d := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        change A z (T z n (ffAutPrecursor z b (ss (n+d)))) = _
        rw [← ff_aut_repeat_head,ff_aut_precursor_cancel]
        exact ih

theorem ff_aut_delay_silent (z : TreeZ) (a b : Bool) (n d k : TreeN) :
    B (oZ z) (T z n (ffAutPrecursor z a (n+ss d))) (ffAutMark z b k) = 𝟘 := by
    rw [ff_aut_delay_exact]
    exact ff_aut_precursor_dark z a b d k

theorem ff_aut_precursors_distinct_ages (z : TreeZ) (a b : Bool) (n d : TreeN) :
    B (oZ z) (ffAutPrecursor z a n) (ffAutPrecursor z b (n+ss d)) = 𝟘 := by
    induction n with
    | nil =>
        rw [omegaHaarCompletion_pair_comm]
        exact ff_aut_precursor_dark z b a d TreeN.zero
    | cons c n ih =>
        cases c
        change B (oZ z) (ffAutBack z (ffAutPrecursor z a n)) (ffAutBack z (ffAutPrecursor z b (n+ss d))) = _
        rw [ff_aut_back_pair]
        exact ih

theorem ff_aut_precursors_distinct_labels (z : TreeZ) (n : TreeN) :
    B (oZ z) (ffAutPrecursor z false n) (ffAutPrecursor z true n) = 𝟘 := by
    induction n with
    | nil =>
        rw [ffAutPrecursor,ffAutPrecursor,ffAutMark,ffAutMark]
        exact p3cs_emitted_orthogonal z _ _ (ff_autonomous_lanes_ne TreeN.zero TreeN.zero)
    | cons a n ih =>
        change B (oZ z) (ffAutBack z (ffAutPrecursor z false n))
          (ffAutBack z (ffAutPrecursor z true n)) = _
        rw [ff_aut_back_pair,ih]

theorem ff_aut_exact_late_unit (z : TreeZ) (b : Bool) (d : TreeN) :
    let x := ffAutPrecursor z b (ss d)
    B (oZ z) x x = 𝟙 ∧
    (∀ a k, B (oZ z) x (ffAutMark z a k) = 𝟘) ∧
    T z (ss d) x = ffAutMark z b TreeN.zero := by
    refine ⟨ff_aut_precursor_unit z b _,fun a k => ff_aut_precursor_dark z b a d k,?_⟩
    have h := ff_aut_delay_exact z b (ss d) TreeN.zero
    rwa [TreeN.add_zero] at h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_aut_back_right
#print axioms LocalStar.Rootless.ff_aut_back_adj
#print axioms LocalStar.Rootless.ff_aut_precursor_unit
#print axioms LocalStar.Rootless.ff_aut_precursor_dark
#print axioms LocalStar.Rootless.ff_aut_delay_exact
#print axioms LocalStar.Rootless.ff_aut_delay_silent
#print axioms LocalStar.Rootless.ff_aut_precursors_distinct_ages

#print axioms LocalStar.Rootless.ff_aut_precursors_distinct_labels
#print axioms LocalStar.Rootless.ff_aut_exact_late_unit
