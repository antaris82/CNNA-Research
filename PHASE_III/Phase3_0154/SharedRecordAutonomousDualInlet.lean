import Phase3_0154.SharedRecordAutonomousDual

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "R" => omegaHaarCompletion_reflection
local notation "lch" => p3daBinaryChild
local notation "ss" => TreeN.succ
local notation "A" => ffAutoDual
local notation "M" => ffDualMark
local notation "T" => ffAutoDualRepeat

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def ffAutoDualBack (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    let o := oZ z
    let x := p3caBack z x
    let x := p3cvEval o (p3cvLetters o [lch,lch]).reverse x
    let x := p3selTransport (-(-TreeZ.oneZ)) o x
    let x := R o (r249Base o TreeN.zero) x
    let x := p3exRunCuts o (ffDualRoute o).reverse x
    p3exRunCuts o (ffSharedWord.map (p3exCut o)).reverse x

theorem ff_aut_dual_back_right (z : TreeZ) (x : H (oZ z)) : A z (ffAutoDualBack z x) = x := by
    unfold ffAutoDual ffAutoDualCorrectedCapture ffSharedCapture ffAutoDualBack
    dsimp only
    rw [p3ex_actual_word_existing]
    have hr (w : List OmegaHaarAnchorIndex) (v : H (oZ z)) :
        p3exRunCuts (oZ z) w (p3exRunCuts (oZ z) w.reverse v) = v := by
        have h := ff_run_inverse (oZ z) w.reverse v
        rwa [List.reverse_reverse] at h
    unfold p3exRunCuts at hr ⊢; rw [hr,hr,omegaHaarCompletion_reflection_involution,p3sel_transport_right_inverse,
        ← p3cv_eval_converter,p3ca_eval_reverse,p3ca_step_back]

theorem ff_aut_dual_back_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutoDualBack z x) (ffAutoDualBack z y) = B (oZ z) x y := by
    rw [← ff_aut_dual_pair,ff_aut_dual_back_right,ff_aut_dual_back_right]

theorem ff_aut_dual_back_adj (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutoDualBack z x) y = B (oZ z) x (A z y) := by
    rw [← ff_aut_dual_pair,ff_aut_dual_back_right]

def ffAutoDualMark (z : TreeZ) (b : Bool) (n : TreeN) : H (oZ z) :=
    M z b (ffAutAge true n)

private theorem ff_aut_dual_mark_age_pos (n : TreeN) : ∃ k, ffAutAge true n = ss k := by
    cases n with
    | nil => exact ⟨TreeN.zero,rfl⟩
    | cons a n => exact ⟨ss (ffAutAge true n),rfl⟩

theorem ff_aut_dual_mark_negative_shift (z : TreeZ) (b : Bool) (n : TreeN) :
    A z (ffAutoDualMark z b n) = G (oZ z) (ffAutoDualMark z b (ss n)) := by
    obtain ⟨k,hk⟩ := ff_aut_dual_mark_age_pos n
    change A z (M z b (ffAutAge true n)) = G (oZ z) (M z b (ss (ss (ffAutAge true n))))
    rw [hk,ff_aut_dual_tail]

private theorem ff_aut_dual_mouth_later_orth (z : TreeZ) (a b : Bool) (n : TreeN) :
    B (oZ z) (ffAutoDualMark z a TreeN.zero) (ffAutoDualMark z b (ss n)) = 𝟘 := by
    unfold ffAutoDualMark
    by_cases h : a = b
    · subst b
      rw [ff_dual_mark_gram,IntrinsicLaneRead.delta,ite_eq_right]
      intro h
      change TreeN.one = ss (ss (ffAutAge true n)) at h
      cases h
    · exact ff_dual_mark_cross z a b h _ _

def ffAutoDualPrecursor (z : TreeZ) (b : Bool) : TreeN → H (oZ z)
    | [] => ffAutoDualMark z b TreeN.zero
    | _::n => ffAutoDualBack z (ffAutoDualPrecursor z b n)

theorem ff_aut_dual_precursor_unit (z : TreeZ) (b : Bool) (n : TreeN) :
    B (oZ z) (ffAutoDualPrecursor z b n) (ffAutoDualPrecursor z b n) = 𝟙 := by
    induction n with
    | nil => rw [ffAutoDualPrecursor,ffAutoDualMark,ff_dual_mark_gram,IntrinsicLaneRead.delta,ite_eq_left rfl]
    | cons a n ih =>
        change B (oZ z) (ffAutoDualBack z (ffAutoDualPrecursor z b n))
          (ffAutoDualBack z (ffAutoDualPrecursor z b n)) = _
        rw [ff_aut_dual_back_pair,ih]

theorem ff_aut_dual_precursor_dark (z : TreeZ) (a b : Bool) (d k : TreeN) :
    B (oZ z) (ffAutoDualPrecursor z a (ss d)) (ffAutoDualMark z b k) = 𝟘 := by
    induction d generalizing k with
    | nil =>
        change B (oZ z) (ffAutoDualBack z (ffAutoDualMark z a TreeN.zero)) (ffAutoDualMark z b k) = _
        rw [ff_aut_dual_back_adj,ff_aut_dual_mark_negative_shift,
            omegaHaarCompletion_pair_neg_right,ff_aut_dual_mouth_later_orth,neg_zero]
    | cons c d ih =>
        cases c
        change B (oZ z) (ffAutoDualBack z (ffAutoDualPrecursor z a (ss d))) (ffAutoDualMark z b k) = _
        rw [ff_aut_dual_back_adj,ff_aut_dual_mark_negative_shift,
            omegaHaarCompletion_pair_neg_right,ih,neg_zero]

private theorem ff_aut_dual_repeat_head (z : TreeZ) (n : TreeN) (x : H (oZ z)) :
    T z n (A z x) = A z (T z n x) := by
    induction n with
    | nil => rfl
    | cons a n ih => cases a; exact congrArg (A z) ih

theorem ff_aut_dual_delay_exact (z : TreeZ) (b : Bool) (n d : TreeN) :
    T z n (ffAutoDualPrecursor z b (n+d)) = ffAutoDualPrecursor z b d := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        change A z (T z n (ffAutoDualBack z (ffAutoDualPrecursor z b (n+d)))) = _
        rw [← ff_aut_dual_repeat_head,ff_aut_dual_back_right]
        exact ih

theorem ff_aut_dual_delay_silent (z : TreeZ) (a b : Bool) (n d k : TreeN) :
    B (oZ z) (T z n (ffAutoDualPrecursor z a (n+ss d))) (ffAutoDualMark z b k) = 𝟘 := by
    rw [ff_aut_dual_delay_exact]
    exact ff_aut_dual_precursor_dark z a b d k

theorem ff_aut_dual_exact_late_unit (z : TreeZ) (b : Bool) (d : TreeN) :
    let x := ffAutoDualPrecursor z b (ss d)
    B (oZ z) x x = 𝟙 ∧
    (∀ a k, B (oZ z) x (ffAutoDualMark z a k) = 𝟘) ∧
    T z (ss d) x = ffAutoDualMark z b TreeN.zero := by
    refine ⟨ff_aut_dual_precursor_unit z b _,fun a k => ff_aut_dual_precursor_dark z b a d k,?_⟩
    have h := ff_aut_dual_delay_exact z b (ss d) TreeN.zero
    rwa [TreeN.add_zero] at h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_aut_dual_back_right
#print axioms LocalStar.Rootless.ff_aut_dual_precursor_dark
#print axioms LocalStar.Rootless.ff_aut_dual_delay_silent
#print axioms LocalStar.Rootless.ff_aut_dual_exact_late_unit
