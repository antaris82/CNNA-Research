import Phase3_0154.SharedRecordAutonomous
import Phase3_0154.SharedRecordDualReadout

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "R" => omegaHaarCompletion_reflection
local notation "base" => (fun o => r249Base o TreeN.zero)
local notation "r" => p3csEmitted
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "L" => p3csStep
local notation "M" => ffDualMark
local notation "ss" => TreeN.succ
local notation "emit" => ([lch,lch] : W)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def ffAutoDualCorrectedCapture (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    ffSharedCapture z (R (oZ z) (base (oZ z)) (p3exRunCuts (oZ z) (ffDualRoute (oZ z)) x))

def ffAutoDual (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    L z (ffAutoDualCorrectedCapture z (p3exActualWord (oZ z) ffSharedWord x))

theorem ff_aut_dual_capture_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutoDualCorrectedCapture z x) (ffAutoDualCorrectedCapture z y) = B (oZ z) x y := by
    unfold ffAutoDualCorrectedCapture
    rw [ff_shared_capture_pair,omegaHaarCompletion_reflection_pair,ff_capture_run_pair]

theorem ff_aut_dual_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutoDual z x) (ffAutoDual z y) = B (oZ z) x y := by
    unfold ffAutoDual
    rw [p3cs_step_pair,ff_aut_dual_capture_pair,p3ex_actual_word_existing,p3ex_actual_word_existing]
    exact ff_capture_run_pair _ _ _ _

private theorem ff_aut_dual_route_binary (z : TreeZ) (b : Bool) :
    R (oZ z) (base (oZ z)) (p3exRunCuts (oZ z) (ffDualRoute (oZ z)) (ffSharedMode (oZ z) b)) =
      p3exRunCuts (oZ z) (ffDualRoute (oZ z)) (ffSharedMode (oZ z) b) := by
    have hh (s : Bool) (v : W) :
        R (oZ z) (base (oZ z)) (ffSigned (oZ z) s (p3daBinaryMode (oZ z) v)) =
          ffSigned (oZ z) s (p3daBinaryMode (oZ z) v) := by
        have h := r234_reflection_fixed (oZ z) (base (oZ z)) _ (p3da_binary_mode_fixed (oZ z) v)
        cases s
        · exact h
        · change R (oZ z) (base (oZ z)) (G (oZ z) (p3daBinaryMode (oZ z) v)) =
            G (oZ z) (p3daBinaryMode (oZ z) v)
          rw [show R (oZ z) (base (oZ z)) (G (oZ z) (p3daBinaryMode (oZ z) v)) =
            G (oZ z) (R (oZ z) (base (oZ z)) (p3daBinaryMode (oZ z) v))
            from ffRunNeg (oZ z) [base (oZ z)] (p3daBinaryMode (oZ z) v),h]
    cases b
    · obtain ⟨s,h⟩ := ff_dual_route_left (oZ z)
      have hm : ffSharedMode (oZ z) false = p3daBinaryMode (oZ z) [lch] := rfl
      rw [hm,h]
      exact hh s _
    · obtain ⟨s,h⟩ := ff_dual_route_right (oZ z)
      have hm : ffSharedMode (oZ z) true = p3daBinaryMode (oZ z) [rch] := rfl
      rw [hm,h]
      exact hh s _

theorem ff_aut_dual_capture_seed (z : TreeZ) (b : Bool) : ∃ s : Bool,
    ffAutoDualCorrectedCapture z (ffSharedMode (oZ z) b) =
      ffSigned (oZ z) s (M z b TreeN.zero) := by
    unfold ffAutoDualCorrectedCapture
    rw [ff_aut_dual_route_binary]
    exact ff_dual_capture_seed z b

theorem ff_aut_dual_entry (z : TreeZ) (b : Bool) (x : H (oZ z)) :
    ffDualWeight z b TreeN.one (ffAutoDual z x) =
      (let a := B (oZ z) (ffSharedMode (oZ z) b) (p3exActualWord (oZ z) ffSharedWord x); a*a) := by
    unfold ffAutoDual ffDualWeight
    have ht := ff_dual_mark_shift z b TreeN.zero
    change L z (M z b TreeN.zero) = M z b TreeN.one at ht
    rw [← ht,p3cs_step_pair]
    obtain ⟨s,h⟩ := ff_aut_dual_capture_seed z b
    let y := p3exActualWord (oZ z) ffSharedWord x
    calc
      _ = B (oZ z) (ffSigned (oZ z) s (M z b TreeN.zero)) (ffAutoDualCorrectedCapture z y) *
          B (oZ z) (ffSigned (oZ z) s (M z b TreeN.zero)) (ffAutoDualCorrectedCapture z y) :=
            (ff_label_signed_square z _ _ s).symm
      _ = _ := by rw [← h,ff_aut_dual_capture_pair]

private theorem ff_aut_dual_shift_hold (z : TreeZ) (b : Bool) (n : TreeN) :
    ffSharedCapture z (M z b (ss n)) = M z b (ss (ss n)) := by
    unfold ffSharedCapture
    cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
    · rw [ff_dual_side_translate]
      apply ff_dual_converter_passes_binary
      intro h
      change rch :: p3ppSpine (ss (ss n)) emit = emit at h
      exact (by intro h; cases congrArg Child.idx h : rch ≠ lch) (List.cons.inj h).1
    · rw [ff_aut_transport_emitted]
      exact p3pp_actual_converter_passes (oZ z) emit (ss (ss n)) (p3cs_spine_ne (ss n) emit)

theorem ff_aut_dual_tail (z : TreeZ) (b : Bool) (n : TreeN) :
    ffAutoDual z (M z b (ss n)) = G (oZ z) (M z b (ss (ss (ss n)))) := by
    unfold ffAutoDual ffAutoDualCorrectedCapture
    have h :
        R (oZ z) (base (oZ z))
          (p3exRunCuts (oZ z) (ffDualRoute (oZ z))
            (p3exActualWord (oZ z) ffSharedWord (M z b (ss n)))) =
          G (oZ z) (M z b (ss n)) := by
        cases b <;> simp only [ffDualMark,Bool.false_eq_true,ite_true,ite_false]
        · apply ff_aut_dual_route_tail (oZ z) (ffDualSideWord (ss n))
          · intro d
            apply omegaHaarAnchorLE_trans _ _ _
              (p3pf_child_le (oZ z) d (p3ppSpine (ss n) emit) rch)
            exact p3pp_spine_le (oZ z) d n [lch,lch,lch]
          · exact p3pp_seed_packet (oZ z) TreeN.two _
        · exact ff_aut_dual_route_tail (oZ z) (p3ppSpine n [lch,lch,lch])
            (fun d => p3pp_spine_le (oZ z) d n [lch,lch,lch]) _ (p3pp_emission_packet (oZ z) _)
    rw [h]
    have hn (x : H (oZ z)) : ffSharedCapture z (G (oZ z) x) = G (oZ z) (ffSharedCapture z x) :=
        ff_dual_capture_sign z true x
    rw [hn,ff_aut_dual_shift_hold]
    have hneg (x : H (oZ z)) : G (oZ z) x = omegaHaarCompletion_scale (oZ z) (-𝟙) x := by
        apply omegaHaarCompletion_pair_ext (oZ z)
        intro w
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [hneg,p3ca_step_scale,ff_dual_mark_shift,← hneg]

theorem ff_aut_dual_weight_shift (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    ffDualWeight z b (ss (ss (ss n))) (ffAutoDual z x) = ffDualWeight z b (ss n) x := by
    unfold ffDualWeight
    let v := M z b (ss (ss (ss n)))
    let u := M z b (ss n)
    calc
      _ = B (oZ z) (ffSigned (oZ z) true v) (ffAutoDual z x) *
          B (oZ z) (ffSigned (oZ z) true v) (ffAutoDual z x) :=
            (ff_label_signed_square z _ _ true).symm
      _ = _ := by
          have h : ffAutoDual z u = ffSigned (oZ z) true v := ff_aut_dual_tail z b n
          rw [← h,ff_aut_dual_pair]

def ffAutoDualRepeat (z : TreeZ) : TreeN → H (oZ z) → H (oZ z)
    | [], x => x
    | _::n, x => ffAutoDual z (ffAutoDualRepeat z n x)

theorem ff_aut_dual_first_record (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    ffDualWeight z b (ffAutAge true n) (ffAutoDualRepeat z n (ffAutoDual z x)) =
      (let a := B (oZ z) (ffSharedMode (oZ z) b) (p3exActualWord (oZ z) ffSharedWord x); a*a) := by
    induction n with
    | nil => exact ff_aut_dual_entry z b x
    | cons h n ih =>
        cases h
        obtain ⟨k,hk⟩ : ∃ k, ffAutAge true n = ss k := by
            cases n with
            | nil => exact ⟨TreeN.zero,rfl⟩
            | cons c n => exact ⟨ss (ffAutAge true n),rfl⟩
        change ffDualWeight z b (ss (ss (ffAutAge true n)))
            (ffAutoDual z (ffAutoDualRepeat z n (ffAutoDual z x))) = _
        rw [hk,ff_aut_dual_weight_shift,← hk]
        exact ih

theorem ff_aut_dual_exact_preparation (z : TreeZ) (b : Bool) (n : TreeN) (x : CNNAExterior.X) :
    ffDualWeight z b (ffAutAge true n)
      (ffAutoDualRepeat z n (ffAutoDual z (p3exEvalQ (oZ z) (ffLift x)))) =
      ffSharedWeight (oZ z) b ffSharedWord x := by
    rw [ff_aut_dual_first_record,ff_shared_local_pair,ff_shared_energy_read]

theorem ff_aut_dual_exclusive_record (z : TreeZ) (n : TreeN) (phase : Bool) :
    let x := p3exEvalQ (oZ z) (ffLift (ffSharedDark phase))
    let y := ffAutoDualRepeat z n (ffAutoDual z x)
    ffDualWeight z (!phase) (ffAutAge true n) y = 𝟘 ∧
    ffDualWeight z phase (ffAutAge true n) y ≠ 𝟘 := by
    have h := ff_shared_dark_energies (oZ z) phase
    simp only [ff_aut_dual_exact_preparation]
    exact ⟨h.2.2.1,h.2.2.2⟩

def ffAutoDualGateCuts (o : N) : List OmegaHaarAnchorIndex :=
    let q := r249Deep o TreeN.zero (TreeN.succ (TreeN.succ TreeN.two)) emit
    [q,base o,q,base o,q]

theorem ff_aut_dual_primitive_count (o : N) :
    LocalStar.countL ffSharedWord + LocalStar.countL (ffDualRoute o ++ [base o]) +
    Word.depth (p3cvLetters o emit) + LocalStar.countL (ffAutoDualGateCuts o) +
    Word.depth (p3cvLetters o emit) = (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))) := by
    rw [p3ps_count_append,ff_dual_route_count,p3cv_letter_count] <;> rfl

theorem ff_aut_dual_native_word (z : TreeZ) (x : H (oZ z)) :
    let o := oZ z
    let u := p3selTransport (-TreeZ.oneZ) o
    let t := p3exRunCuts o (ffSharedWord.map (p3exCut o)) x
    let c := p3exRunCuts o (ffDualRoute o ++ [base o]) t
    let a := p3cvEval o (p3cvLetters o emit) (u c)
    let w := p3exRunCuts o (ffAutoDualGateCuts o) a
    p3cvEval o (p3cvLetters o emit) (u w) = ffAutoDual z x := by
    dsimp only
    rw [p3ex_run_append,p3cv_eval_converter,p3cv_eval_converter]
    unfold ffAutoDual ffAutoDualCorrectedCapture ffSharedCapture p3csStep
    rw [p3ex_actual_word_existing]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_aut_dual_capture_seed
#print axioms LocalStar.Rootless.ff_aut_dual_pair
#print axioms LocalStar.Rootless.ff_aut_dual_entry
#print axioms LocalStar.Rootless.ff_aut_dual_tail
#print axioms LocalStar.Rootless.ff_aut_dual_weight_shift

#print axioms LocalStar.Rootless.ff_aut_dual_first_record
#print axioms LocalStar.Rootless.ff_aut_dual_primitive_count

#print axioms LocalStar.Rootless.ff_aut_dual_native_word

#print axioms LocalStar.Rootless.ff_aut_dual_exclusive_record
