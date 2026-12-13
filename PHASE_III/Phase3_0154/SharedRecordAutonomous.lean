import Phase3_0154.SharedRecordAutonomousTail

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "B" => omegaHaarCompletion_pair
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "lch" => p3daBinaryChild
local notation "U" => (fun z : TreeZ => p3selTransport (-TreeZ.oneZ) (oZ z))
local notation "rt" => (fun o w => omegaSelectedWordNode TreeN.zero o w)
local notation "ss" => TreeN.succ

def ffAutonomousStep (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    p3csStep z (ffCaptureTwo z (p3exActualWord (oZ z) ffSharedWord x))

theorem ff_autonomous_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffAutonomousStep z x) (ffAutonomousStep z y) = B (oZ z) x y := by
  unfold ffAutonomousStep
  rw [p3cs_step_pair,ff_capture_two_pair,p3ex_actual_word_existing,p3ex_actual_word_existing]
  exact ff_capture_run_pair (oZ z) (ffSharedWord.map (p3exCut (oZ z))) x y

theorem ff_aut_transport_emitted (z : TreeZ) (n : TreeN) :
    p3selTransport (-TreeZ.oneZ) (oZ z) (r z n) = r z (ss n) := by
  unfold p3csEmitted
  let w : W := [lch,lch]
  obtain ⟨j,hj⟩ := p3cs_spine_root (oZ z) n w ((z+TreeZ.oneZ)+TreeZ.oneZ) rfl
  have ht : omegaTranslate TreeN.zero (-(-TreeZ.oneZ)) (rt (oZ z) (p3ppSpine n w)) =
      rt (oZ z) (p3ppSpine (ss n) w) := by
    dsimp only
    rw [neg_neg,p3cs_spine_succ,omegaSelectedWordNode_cons,hj]
    rfl
  change p3selTransport (-TreeZ.oneZ) (oZ z)
    (p3cvT (oZ z) (p3ppSpine n w) (e (oZ z) (p3ppSpine n w))) = _
  rw [p3cs_T_transport (oZ z) (-TreeZ.oneZ) _ _ _ ht,p3cs_mode_transport (oZ z) _ _ _ ht]

theorem ff_autonomous_shift (z : TreeZ) (n : TreeN) :
    ffAutonomousStep z (r z (ss n)) = r z (ss (ss (ss n))) := by
  unfold ffAutonomousStep ffCaptureTwo
  have hp : P3ppPacket (oZ z) TreeN.two (p3ppSpine n [lch,lch,lch]) (r z (ss n)) :=
    p3pp_emission_packet (oZ z) (p3ppSpine n [lch,lch,lch])
  rw [ff_aut_capture_route_tail (oZ z) n _ hp,ff_aut_transport_emitted]
  have hD := p3pp_actual_converter_passes (oZ z) [lch,lch,lch] (ss n)
    (p3cs_spine_ne n [lch,lch,lch])
  change p3cvT (oZ z) [lch,lch,lch] (r z (ss (ss n))) = r z (ss (ss n)) at hD
  rw [hD]
  have hC := p3pp_actual_converter_passes (oZ z) [lch,lch] (ss (ss n))
    (p3cs_spine_ne (ss n) [lch,lch])
  change p3cvT (oZ z) [lch,lch] (r z (ss (ss n))) = r z (ss (ss n)) at hC
  rw [hC,p3cs_actual_shift]

theorem ff_autonomous_entry (z : TreeZ) (b : Bool) (x : H (oZ z)) :
    ffLabelSquare z (ss (ffCaptureSlot b)) (ffAutonomousStep z x) =
      (let a := B (oZ z) (ffSharedMode (oZ z) b) (p3exActualWord (oZ z) ffSharedWord x); a*a) := by
  unfold ffAutonomousStep ffLabelSquare
  rw [← p3cs_actual_shift,p3cs_step_pair]
  obtain ⟨s,hs⟩ := ff_capture_two_seed z b
  let y := p3exActualWord (oZ z) ffSharedWord x
  calc
    _ = B (oZ z) (ffSigned (oZ z) s (r z (ffCaptureSlot b))) (ffCaptureTwo z y) *
        B (oZ z) (ffSigned (oZ z) s (r z (ffCaptureSlot b))) (ffCaptureTwo z y) :=
          (ff_label_signed_square z _ _ s).symm
    _ = _ := by rw [← hs,ff_capture_two_pair]

def ffAutAge : Bool → TreeN → TreeN
    | b, [] => ss (ffCaptureSlot b)
    | b, _::n => ss (ss (ffAutAge b n))

def ffAutRepeat (z : TreeZ) : TreeN → H (oZ z) → H (oZ z)
    | [], x => x
    | _::n, x => ffAutonomousStep z (ffAutRepeat z n x)

private theorem ff_aut_age_pos (b : Bool) (n : TreeN) : ∃ k, ffAutAge b n = ss k := by
  cases n with
  | nil => exact ⟨ffCaptureSlot b,rfl⟩
  | cons c n => exact ⟨ss (ffAutAge b n),rfl⟩

theorem ff_autonomous_record_shift (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    ffLabelSquare z (ffAutAge b (ss n)) (ffAutonomousStep z x) = ffLabelSquare z (ffAutAge b n) x := by
  obtain ⟨k,hk⟩ := ff_aut_age_pos b n
  unfold ffLabelSquare
  change B (oZ z) (r z (ss (ss (ffAutAge b n)))) (ffAutonomousStep z x) *
    B (oZ z) (r z (ss (ss (ffAutAge b n)))) (ffAutonomousStep z x) = _
  rw [hk,← ff_autonomous_shift z k,ff_autonomous_pair]

theorem ff_autonomous_first_record (z : TreeZ) (b : Bool) (n : TreeN) (x : H (oZ z)) :
    ffLabelSquare z (ffAutAge b n) (ffAutRepeat z n (ffAutonomousStep z x)) =
      (let a := B (oZ z) (ffSharedMode (oZ z) b) (p3exActualWord (oZ z) ffSharedWord x); a*a) := by
  induction n with
  | nil => exact ff_autonomous_entry z b x
  | cons c n ih =>
    cases c
    change ffLabelSquare z (ffAutAge b (ss n)) (ffAutonomousStep z (ffAutRepeat z n (ffAutonomousStep z x))) = _
    rw [ff_autonomous_record_shift]
    exact ih

theorem ff_autonomous_lanes_ne (n m : TreeN) : ffAutAge false n ≠ ffAutAge true m := by
  induction n generalizing m with
  | nil =>
    cases m with
    | nil => intro h; cases h
    | cons c m =>
      intro h
      have h' := (List.cons.inj (List.cons.inj h).2).2
      exact (ff_aut_age_pos true m).elim (fun k hk => by rw [hk] at h'; cases h')
  | cons c n ih =>
    cases m with
    | nil =>
      intro h
      have h' := (List.cons.inj h).2
      cases h'
    | cons d m =>
      intro h
      exact ih m (List.cons.inj (List.cons.inj h).2).2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_autonomous_pair
#print axioms LocalStar.Rootless.ff_autonomous_shift
#print axioms LocalStar.Rootless.ff_autonomous_entry
#print axioms LocalStar.Rootless.ff_autonomous_record_shift
#print axioms LocalStar.Rootless.ff_autonomous_first_record

#print axioms LocalStar.Rootless.ff_autonomous_lanes_ne
