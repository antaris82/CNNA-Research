import Phase3_0154.SharedRecordTwoPorts

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "r" => p3csEmitted
local notation "L" => p3csStep

def ffLabelSlot (b : Bool) : TreeN → TreeN
    | [] => ffCaptureSlot b
    | _::n => TreeN.succ (ffLabelSlot b n)

def ffLabelAdvance (z : TreeZ) : TreeN → H (oZ z) → H (oZ z)
    | [], x => x
    | _::n, x => L z (ffLabelAdvance z n x)

def ffLabelSquare (z : TreeZ) (k : TreeN) (x : H (oZ z)) : TreeR QStar :=
    let a := B (oZ z) (r z k) x
    a*a

theorem ff_label_slots_ne (n : TreeN) : ffLabelSlot false n ≠ ffLabelSlot true n := by
    induction n with
    | nil => intro h; cases h
    | cons _ n ih => intro h; exact ih (List.cons.inj h).2

theorem ff_label_weight_transport (z : TreeZ) (n : TreeN) (b : Bool) (x : H (oZ z)) :
    ffLabelSquare z (ffLabelSlot b n) (ffLabelAdvance z n x) = ffLabelSquare z (ffCaptureSlot b) x := by
    induction n with
    | nil => rfl
    | cons _ n ih =>
        change ffLabelSquare z (TreeN.succ (ffLabelSlot b n)) (L z (ffLabelAdvance z n x)) = _
        unfold ffLabelSquare
        rw [← p3cs_actual_shift,p3cs_step_pair]
        exact ih

theorem ff_label_signed_square (z : TreeZ) (a x : H (oZ z)) (s : Bool) :
    B (oZ z) (ffSigned (oZ z) s a) x * B (oZ z) (ffSigned (oZ z) s a) x =
      B (oZ z) a x * B (oZ z) a x := by
    cases s
    · rfl
    · change B (oZ z) (omegaHaarCompletion_neg (oZ z) a) x *
           B (oZ z) (omegaHaarCompletion_neg (oZ z) a) x = _
      rw [omegaHaarCompletion_pair_neg_left,neg_mul,mul_neg,neg_neg]

theorem ff_label_record_all (z : TreeZ) (n : TreeN) (b : Bool) (gs : List CNNAExterior.Letter)
    (x : CNNAExterior.X) :
    ffLabelSquare z (ffLabelSlot b n)
      (ffLabelAdvance z n (ffCaptureTwo z (p3exActualWord (oZ z) gs (p3exEvalQ (oZ z) (ffLift x))))) =
      ffSharedWeight (oZ z) b gs x := by
    rw [ff_label_weight_transport]
    obtain ⟨s,hs⟩ := ff_capture_two_seed z b
    let y := p3exActualWord (oZ z) gs (p3exEvalQ (oZ z) (ffLift x))
    calc
      _ = B (oZ z) (ffSigned (oZ z) s (r z (ffCaptureSlot b))) (ffCaptureTwo z y) *
          B (oZ z) (ffSigned (oZ z) s (r z (ffCaptureSlot b))) (ffCaptureTwo z y) :=
            (ff_label_signed_square z _ _ s).symm
      _ = ffSharedWeight (oZ z) b gs x := by
          rw [← hs,ff_capture_two_pair,ff_shared_local_pair,ff_shared_energy_read]

theorem ff_label_exclusive_record (z : TreeZ) (n : TreeN) (phase : Bool) :
    let y := ffLabelAdvance z n (ffCaptureTwo z (ffSharedAfter (oZ z) phase))
    ffLabelSquare z (ffLabelSlot (!phase) n) y = 𝟘 ∧
    ffLabelSquare z (ffLabelSlot phase n) y ≠ 𝟘 := by
    have h := ff_shared_dark_energies (oZ z) phase
    simp only [ffSharedAfter,ff_label_record_all]
    exact ⟨h.2.2.1,h.2.2.2⟩

theorem ff_label_late_pulse (z : TreeZ) (n : TreeN) (b : Bool)
    (x : H (oZ z)) (k : TreeR QStar) :
    ffLabelSquare z (ffLabelSlot b (TreeN.succ n))
      (omegaHaarCompletion_add (oZ z) (L z x)
        (omegaHaarCompletion_scale (oZ z) k (r z TreeN.zero))) =
    ffLabelSquare z (ffLabelSlot b n) x := by
    unfold ffLabelSquare
    let y := omegaHaarCompletion_add (oZ z) (L z x)
        (omegaHaarCompletion_scale (oZ z) k (r z TreeN.zero))
    change B (oZ z) (r z (TreeN.succ (ffLabelSlot b n))) y *
      B (oZ z) (r z (TreeN.succ (ffLabelSlot b n))) y = _
    have h := ff_shared_late_pulse z (ffLabelSlot b n) x k
    change B (oZ z) (r z (TreeN.succ (ffLabelSlot b n))) y = _ at h
    rw [h]

theorem ff_label_capture_count (z : TreeZ) :
    LocalStar.countL (ffCaptureRoute (oZ z)) +
      Word.depth (p3cvLetters (oZ z) [p3daBinaryChild,p3daBinaryChild,p3daBinaryChild]) +
      Word.depth (p3cvLetters (oZ z) [p3daBinaryChild,p3daBinaryChild]) = (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))) := by
    rw [ff_capture_route_count,p3cv_letter_count,p3cv_letter_count] <;> rfl

theorem ff_label_capture_word (z : TreeZ) (x : H (oZ z)) :
    p3cvEval (oZ z) (p3cvLetters (oZ z) [p3daBinaryChild,p3daBinaryChild])
      (p3cvEval (oZ z) (p3cvLetters (oZ z) [p3daBinaryChild,p3daBinaryChild,p3daBinaryChild])
        (p3selTransport (-TreeZ.oneZ) (oZ z) (p3exRunCuts (oZ z) (ffCaptureRoute (oZ z)) x))) =
      ffCaptureTwo z x := by
    rw [p3cv_eval_converter,p3cv_eval_converter]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_label_slots_ne
#print axioms LocalStar.Rootless.ff_label_record_all
#print axioms LocalStar.Rootless.ff_label_exclusive_record
#print axioms LocalStar.Rootless.ff_label_late_pulse
#print axioms LocalStar.Rootless.ff_label_capture_count

#print axioms LocalStar.Rootless.ff_label_capture_word
