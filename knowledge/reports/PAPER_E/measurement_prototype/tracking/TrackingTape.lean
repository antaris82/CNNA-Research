import TrackingCell
import ActiveTape

/-!
Draft by the reviewer (Claude).  Tracking of the active tape at ANY fixed gain.

For the tape `walk P K Y t` of ActiveTape (one fresh element per tick, control
K*(Y - (mass+1)P), protected roll of all older elements) and every drive Y that
starts in [0,P], never decreases and grows by at most P per tick,

    mass * P ≤ Y t ≤ mass * P + P        for every t,

provided 0 ≤ K, 0 ≤ P and 1 ≤ K*P.  No margin, horizon or exact trace is
assumed; partially released elements are included with their lamp weight.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i4" => s (s (s (s o)))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Pr" => omegaHaarCompletion_reminimize
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound

variable (p : N) (g : FFLateralSite)

theorem roll_span {q : Prop} {v : H p} (h : Span p g q v) : Span p g q (Roll p g v) := by
  induction h with
  | ready hq => rw [ff_drp_phase_release_round_ready]; exact .ready hq
  | old n => rw [ff_drp_phase_release_round_old]; exact .old (s n)
  | add _ _ h₁ h₂ => rw [round_add]; exact .add h₁ h₂
  | scale r _ h => rw [round_scale]; exact .scale r h

private theorem cutReady : Pr p (lampCut g) (Ready p g) = omegaHaarCompletion_zero p :=
  (ff_drp_phase_release_initial_dark p g).1

private theorem cutRec (n : TreeN) : Pr p (lampCut g) (Rec p g n) =
    ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ n :=
  (ff_drp_phase_release_record_cut p g n).2

private theorem gramShift (n m : TreeN) :
    B p (ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s (s n)))
        (ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s (s m))) =
    B p (ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s n))
        (ffDRPReleaseMode p g ⟨s (s o),by decide +kernel⟩ (s m)) := by
  by_cases h : n = m
  · subst m
    exact ((ff_buffer_arm_gram p g.node i4 ⟨s (s o),by decide +kernel⟩).1 (s (s n))).trans
      ((ff_buffer_arm_gram p g.node i4 ⟨s (s o),by decide +kernel⟩).1 (s n)).symm
  · exact ((ff_buffer_arm_gram p g.node i4 ⟨s (s o),by decide +kernel⟩).2 (s (s n)) (s (s m))
        (fun e => h (TreeN.succ_injective (TreeN.succ_injective e)))).trans
      ((ff_buffer_arm_gram p g.node i4 ⟨s (s o),by decide +kernel⟩).2 (s n) (s m)
        (fun e => h (TreeN.succ_injective e))).symm

/-- The protected roll preserves the lamp pairing on ready-or-recorded spans. -/
theorem roll_lampPair {v w : H p} (hv : Span p g True v) (hw : Span p g True w) :
    lampPair p g (Roll p g v) (Roll p g w) = lampPair p g v w := by
  unfold lampPair
  induction hv with
  | ready _ =>
    rw [ff_drp_phase_release_round_ready,cutReady,omegaHaarCompletion_pair_zero_left,
      omegaHaarCompletion_pair_zero_left]
  | old n =>
    induction hw with
    | ready _ =>
      rw [ff_drp_phase_release_round_ready,cutReady,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_zero_right]
    | old m =>
      rw [ff_drp_phase_release_round_old,ff_drp_phase_release_round_old,
        cutRec,cutRec,cutRec,cutRec]
      exact gramShift p g n m
    | add _ _ h₁ h₂ =>
      rw [round_add,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right,
        h₁,h₂,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right]
    | scale _ _ h =>
      rw [round_scale,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_right,
        h,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_right]
  | add _ _ h₁ h₂ =>
    rw [round_add,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_left,
      h₁,h₂,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_left]
  | scale _ _ h =>
    rw [round_scale,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_left,
      h,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_left]

theorem roll_lamp {v : H p} (hv : Span p g True v) : lamp p g (Roll p g v) = lamp p g v := by
  have t := roll_lampPair p g hv hv
  unfold lampPair at t
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at t
  exact t

/-- Every entry is a combination of Ready and aged records. -/
def liveTape : List (H p) → Prop
  | [] => True
  | v::xs => Span p g True v ∧ liveTape xs

theorem live_shift {xs : List (H p)} (h : liveTape p g xs) :
    liveTape p g (shift p g xs) ∧ mass p g (shift p g xs) = mass p g xs := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons v xs ih =>
    obtain ⟨hs,hm⟩ := ih h.2
    change (Span p g True (Roll p g v) ∧ liveTape p g (shift p g xs)) ∧
      lamp p g (Roll p g v) + mass p g (shift p g xs) = lamp p g v + mass p g xs
    rw [hm,roll_lamp p g h.1]
    exact ⟨⟨roll_span p g h.1,hs⟩,rfl⟩

theorem live_walk (P K : F) (Y : TreeN → F) (t : TreeN) : liveTape p g (walk p g P K Y t) := by
  induction t with
  | nil => exact trivial
  | cons h t ih =>
    cases h
    exact ⟨contact_span p g K _ (.ready trivial) (fun _ => Or.inl trivial),(live_shift p g ih).1⟩

/-- One tick adds exactly the yield of the local excess to the tally. -/
theorem mass_step (P K : F) (Y : TreeN → F) (t : TreeN) :
    mass p g (walk p g P K Y (s t)) =
      yield (K*(Y (s t) + -((mass p g (walk p g P K Y t)+𝟙)*P))) + mass p g (walk p g P K Y t) := by
  change lamp p g (fresh p g P K (Y (s t)) (walk p g P K Y t)) +
    mass p g (shift p g (walk p g P K Y t)) = _
  rw [(live_shift p g (live_walk p g P K Y t)).2,fresh,fresh_lamp]

private theorem alg (Y c P : F) : P + (Y + -(c + P)) = Y + -c := by
  rw [neg_add,← add_assoc Y (-c) (-P),add_left_comm P (Y + -c) (-P),add_neg_cancel,add_zero]

/-- Fixed-gain tracking: the recorded lamp weight follows the drive within one price. -/
theorem tracking {P K : F} (hk : 𝟘 ≤ K) (hp : 𝟘 ≤ P) (hg : 𝟙 ≤ K*P) (Y : TreeN → F)
    (h0 : 𝟘 ≤ Y o) (h1 : Y o ≤ P) (hm : ∀ t, Y t ≤ Y (s t)) (hi : ∀ t, Y (s t) ≤ Y t + P)
    (t : TreeN) :
    mass p g (walk p g P K Y t) * P ≤ Y t ∧ Y t ≤ mass p g (walk p g P K Y t) * P + P := by
  induction t with
  | nil =>
    change (𝟘:F) * P ≤ Y o ∧ Y o ≤ (𝟘:F) * P + P
    rw [zero_mul,zero_add]
    exact ⟨h0,h1⟩
  | cons h t ih =>
    cases h
    obtain ⟨lo,hi'⟩ := ih
    have e : (mass p g (walk p g P K Y t)+𝟙)*P = mass p g (walk p g P K Y t)*P + P := by
      rw [right_distrib,one_mul]
    change mass p g (walk p g P K Y (s t)) * P ≤ Y (s t) ∧
      Y (s t) ≤ mass p g (walk p g P K Y (s t)) * P + P
    rw [mass_step,right_distrib,e]
    constructor
    · have hx : (𝟘:F) ≤ P + (Y (s t) + -(mass p g (walk p g P K Y t)*P + P)) := by
        rw [alg]
        have u := TreeR.add_le_add_right (-(mass p g (walk p g P K Y t)*P))
          (TreeR.le_trans lo (hm t))
        rwa [add_neg_cancel] at u
      have w := yield_within hk hp hx
      rw [alg] at w
      have v := TreeR.add_le_add_right (mass p g (walk p g P K Y t)*P) w
      rwa [add_assoc (Y (s t)),neg_add_cancel,add_zero] at v
    · have hx : Y (s t) + -(mass p g (walk p g P K Y t)*P + P) ≤ P := by
        have u := TreeR.le_trans (hi t) (TreeR.add_le_add_right P hi')
        have v := TreeR.add_le_add_right (-(mass p g (walk p g P K Y t)*P + P)) u
        rwa [add_right_comm,add_neg_cancel,zero_add] at v
      have w := yield_covers hk hp hg hx
      have v := TreeR.add_le_add_right (mass p g (walk p g P K Y t)*P + P) w
      rwa [add_assoc (Y (s t)),neg_add_cancel,add_zero,← add_assoc] at v

end CNNA.PaperEActivation
