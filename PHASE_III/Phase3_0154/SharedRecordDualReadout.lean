import Phase3_0154.SharedRecordDualCapture
import Phase3_0148.IntrinsicLaneRead
import Phase3_0145.GlobalOutput

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "r" => p3csEmitted
local notation "L" => p3csStep
local notation "M" => ffDualMark

theorem ff_dual_mark_shift (z : TreeZ) (b : Bool) (k : TreeN) :
    L z (M z b k) = M z b (TreeN.succ k) := by
    cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
    · exact ff_dual_side_shift z k
    · exact p3cs_actual_shift z k

theorem ff_dual_mark_gram (z : TreeZ) (b : Bool) (j k : TreeN) :
    B (oZ z) (M z b j) (M z b k) = IntrinsicLaneRead.delta j k := by
    by_cases h : j = k
    · subst k
      rw [IntrinsicLaneRead.delta,ite_eq_left rfl]
      cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
      · exact ff_dual_side_unit z j
      · exact p3cs_emitted_unit z j
    · rw [IntrinsicLaneRead.delta,ite_eq_right h]
      cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
      · exact ff_dual_side_orth z j k h
      · exact p3cs_emitted_orthogonal z j k h

theorem ff_dual_mark_cross (z : TreeZ) (a b : Bool) (h : a ≠ b) (j k : TreeN) :
    B (oZ z) (M z a j) (M z b k) = 𝟘 := by
    cases a <;> cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
    · exact (h rfl).elim
    · exact ff_dual_side_main_orth z j k
    · rw [omegaHaarCompletion_pair_comm]
      exact ff_dual_side_main_orth z k j
    · exact (h rfl).elim

theorem ff_dual_mark_protected (z : TreeZ) (b : Bool) (k : TreeN) :
    p3euOutput (OmegaNode.spine (z+TreeZ.oneZ)) (oZ z) (M z b k) = M z b k := by
    refine (p3ev_output_eq z _).trans ?_
    cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
    · exact ff_dual_side_protected z k _
    · exact p3ra_concrete_corrected_emission z k _

theorem ff_dual_captured_slot_invariant (z : TreeZ) (b : Bool) (n : TreeN) (y : H (oZ z)) :
    B (oZ z) (M z b n) (ffLabelAdvance z n y) = B (oZ z) (M z b TreeN.zero) y := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        change B (oZ z) (M z b (TreeN.succ n)) (L z (ffLabelAdvance z n y)) = _
        rw [← ff_dual_mark_shift,p3cs_step_pair]
        exact ih

def ffDualWeight (z : TreeZ) (b : Bool) (k : TreeN) (x : H (oZ z)) : TreeR QStar :=
    let a := B (oZ z) (M z b k) x
    a*a

theorem ff_dual_record_all (z : TreeZ) (b : Bool) (n : TreeN) (gs : List CNNAExterior.Letter)
    (x : CNNAExterior.X) :
    ffDualWeight z b n
      (ffLabelAdvance z n (ffDualCapture z (p3exActualWord (oZ z) gs (p3exEvalQ (oZ z) (ffLift x))))) =
      ffSharedWeight (oZ z) b gs x := by
    rw [ffDualWeight,ff_dual_captured_slot_invariant]
    obtain ⟨s,hs⟩ := ff_dual_capture_seed z b
    let y := p3exActualWord (oZ z) gs (p3exEvalQ (oZ z) (ffLift x))
    calc
      _ = B (oZ z) (ffSigned (oZ z) s (M z b TreeN.zero)) (ffDualCapture z y) *
          B (oZ z) (ffSigned (oZ z) s (M z b TreeN.zero)) (ffDualCapture z y) :=
          (ff_label_signed_square z _ _ s).symm
      _ = _ := by
          rw [← hs,ff_dual_capture_pair,ff_shared_local_pair,ff_shared_energy_read]

theorem ff_dual_exclusive (z : TreeZ) (n : TreeN) (phase : Bool) :
    let y := ffLabelAdvance z n (ffDualCapture z (ffSharedAfter (oZ z) phase))
    ffDualWeight z (!phase) n y = 𝟘 ∧ ffDualWeight z phase n y ≠ 𝟘 := by
    have h := ff_shared_dark_energies (oZ z) phase
    simp only [ffSharedAfter,ff_dual_record_all]
    exact ⟨h.2.2.1,h.2.2.2⟩

def ffDualAperture (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) : H (oZ z) :=
    IntrinsicLaneRead.finiteLine (M z b) x n

theorem ff_dual_aperture_symmetric (z : TreeZ) (b : Bool) (n : TreeN) (x y : H (oZ z)) :
    B (oZ z) (ffDualAperture z b n x) y = B (oZ z) x (ffDualAperture z b n y) :=
    IntrinsicLaneRead.finiteLine_symmetric _ x y n

theorem ff_dual_aperture_idempotent (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    ffDualAperture z b n (ffDualAperture z b n x) = ffDualAperture z b n x := by
    unfold ffDualAperture
    apply IntrinsicLaneRead.finiteLine_congr
    intro j hj
    rw [IntrinsicLaneRead.finiteLine_coeff _ (ff_dual_mark_gram z b),ite_eq_left hj]

theorem ff_dual_late_pulse (z : TreeZ) (a b : Bool) (n : TreeN) (x : H (oZ z))
    (k : TreeR QStar) :
    B (oZ z) (M z a (TreeN.succ n))
      (omegaHaarCompletion_add (oZ z) (L z x) (S (oZ z) k (M z b TreeN.zero))) =
    B (oZ z) (M z a n) x := by
    have hz : B (oZ z) (M z a (TreeN.succ n)) (M z b TreeN.zero) = 𝟘 := by
        by_cases h : a = b
        · subst b
          rw [ff_dual_mark_gram,IntrinsicLaneRead.delta,ite_eq_right (by intro h; cases h)]
        · exact ff_dual_mark_cross z a b h _ _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hz,mul_zero,
        add_zero,← ff_dual_mark_shift,p3cs_step_pair]

theorem ff_dual_aperture_bounds (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    let E := ffDualAperture z b n
    𝟘 ≤ B (oZ z) x (E x) ∧ B (oZ z) x (E x) ≤ B (oZ z) x x := by
    let E := ffDualAperture z b n
    have h : B (oZ z) (E x) (E x) = B (oZ z) x (E x) := by
        rw [show B (oZ z) (E x) (E x) = B (oZ z) x (E (E x)) from
            ff_dual_aperture_symmetric z b n x (E x)]
        rw [show E (E x) = E x from ff_dual_aperture_idempotent z b n x]
    have hpos : 𝟘 ≤ B (oZ z) (E x) (E x) := by
        rw [omegaHaarCompletion_pair_self]
        exact omegaHaarCompletion_energy_nonneg (oZ z) _
    have hc : B (oZ z) (D (oZ z) x (E x)) (D (oZ z) x (E x)) =
        B (oZ z) x x + -B (oZ z) x (E x) := by
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm (oZ z) (E x) x,
            h,add_neg_cancel,neg_zero,add_zero]
    have hcp : 𝟘 ≤ B (oZ z) (D (oZ z) x (E x)) (D (oZ z) x (E x)) := by
        rw [omegaHaarCompletion_pair_self]
        exact omegaHaarCompletion_energy_nonneg (oZ z) _
    rw [hc] at hcp
    have hh := TreeR.add_le_add_right (B (oZ z) x (E x)) hcp
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
    exact ⟨h ▸ hpos,hh⟩

theorem ff_dual_aperture_zero (z : TreeZ) (a : Bool) (n : TreeN) :
    ffDualAperture z a n (Z (oZ z)) = Z (oZ z) := by
        induction n with
        | nil => rfl
        | cons u n ih =>
            unfold ffDualAperture at ih ⊢
            rw [IntrinsicLaneRead.finiteLine,ih,IntrinsicLaneRead.line,omegaHaarCompletion_pair_zero_right,
                omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem ff_dual_aperture_rejects_other (z : TreeZ) (a b : Bool) (h : a ≠ b) (n k : TreeN) :
    ffDualAperture z a n (M z b k) = Z (oZ z) := by
    rw [← ff_dual_aperture_zero z a n]
    unfold ffDualAperture
    apply IntrinsicLaneRead.finiteLine_congr
    intro j hj
    rw [ff_dual_mark_cross z a b h,omegaHaarCompletion_pair_zero_right]

theorem ff_dual_aperture_disjoint (z : TreeZ) (a b : Bool) (h : a ≠ b) (n m : TreeN)
    (x : H (oZ z)) :
    ffDualAperture z a n (ffDualAperture z b m x) = Z (oZ z) := by
    rw [← ff_dual_aperture_zero z a n]
    unfold ffDualAperture
    apply IntrinsicLaneRead.finiteLine_congr
    intro j hj
    change B (oZ z) (M z a j) (ffDualAperture z b m x) = _
    rw [← ff_dual_aperture_symmetric,ff_dual_aperture_rejects_other z b a (Ne.symm h),
        omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

theorem ff_dual_aperture_reads_mark (z : TreeZ) (b : Bool) (n k : TreeN)
    (hk : TreeN.PathLT k n) :
    B (oZ z) (M z b k) (ffDualAperture z b n (M z b k)) = 𝟙 := by
    unfold ffDualAperture
    rw [IntrinsicLaneRead.finiteLine_coeff _ (ff_dual_mark_gram z b),ite_eq_left hk,ff_dual_mark_gram,IntrinsicLaneRead.delta,ite_eq_left rfl]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_dual_mark_shift
#print axioms LocalStar.Rootless.ff_dual_mark_cross
#print axioms LocalStar.Rootless.ff_dual_mark_protected
#print axioms LocalStar.Rootless.ff_dual_record_all
#print axioms LocalStar.Rootless.ff_dual_exclusive
#print axioms LocalStar.Rootless.ff_dual_aperture_idempotent
#print axioms LocalStar.Rootless.ff_dual_aperture_rejects_other
#print axioms LocalStar.Rootless.ff_dual_aperture_reads_mark

#print axioms LocalStar.Rootless.ff_dual_late_pulse

#print axioms LocalStar.Rootless.ff_dual_aperture_disjoint

#print axioms LocalStar.Rootless.ff_dual_aperture_bounds
