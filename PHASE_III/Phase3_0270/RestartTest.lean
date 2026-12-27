import Phase3_0270.AffineLimit
import Phase3_0270.Threshold

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "four" => (s (s TreeN.two))
local notation "X" => (turn ideal four)
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "U" => omegaHaarCompletion_responseStep

theorem interior_deposit (k : TreeN) : deposit false (turn ideal k) < 𝟙 := by
  have hh : 𝟘 < deposit true (turn ideal k) := by
    have hl := (bounds true ideal k).1
    rw [calibrated_deposit] at hl ⊢
    apply eval_strict_pos _ hl
    intro hz
    have he := (eval_injective_zero (feed true k).1 (feed true k).2 hz).1
    change halfQ = 𝟘 at he
    exact LocalStar.ne_zero_of_pos (eps_pos u) he
  have hf := TreeR.add_lt_add_right (deposit false (turn ideal k)) hh
  rwa [zero_add,add_comm (deposit true _),sum_deposit,ideal_unit] at hf

theorem restarted_silent (p : N) (k : TreeN) : ¬fires p (turn ideal k) false o := by
  have hp : capacity (turn ideal k) = 𝟙 := by
    rw [capacity,turn_norm]
    exact ideal_unit
  apply initial_silence _ _ _ (by rw [hp]; exact TreeR.zero_lt_one)
  have he : pick false u = o := by
    have hh := total_after_zero apparatus.out o
    rw [pick_run]
    exact TreeN.le_antisymm (by have ht := TreeN.le_add (run 𝟘 weight (s o)).1 (run 𝟘 counterWeight (s o)).1; rw [hh] at ht; exact ht) (TreeN.zero_le _)
  unfold Stable credit
  rw [← cell_iff,he,hp]
  change Cell 𝟙 (𝟘+deposit false (turn (turn ideal k) o)) o
  rw [zero_add,turn_zero,Cell,TreeR.natR_zero,zero_mul,successor,TreeR.natR_zero,zero_add,mul_one]
  exact ⟨(bounds _ _ _).1,interior_deposit k⟩

theorem same_future (p : N) (n : TreeN) :
    journey p ideal (four+n) = journey p X n := by
  induction n with
  | nil =>
    rw [show ([] : TreeN) = o from rfl,TreeN.add_zero,journey,SyncOmega.split_run,
      SyncOmega.pure,free p ideal]
    have h : SyncOmega.sign four = 𝟙 := by
      change - - - -(𝟙:F) = 𝟙
      rw [neg_neg,neg_neg]
    rw [h,omegaHaarCompletion_scale_one]
    rfl
  | cons d n ih =>
    cases d
    change journey p ideal (four+s n) = journey p X (s n)
    rw [TreeN.add_succ]
    exact congrArg (U p A B) ih

theorem restart_conflict (p : N) :
    capacity X=𝟙 ∧ (∀ n, journey p ideal (four+n) = journey p X n) ∧
    fires p ideal false four ∧ ¬fires p X false o := by
  refine ⟨?_,same_future p,(PaperEContact.Affine.marks p).2.2.2,restarted_silent p four⟩
  rw [capacity,turn_norm]
  exact ideal_unit

theorem no_future_decoder (p : N) :
    ¬∃ D : (TreeN → V p) → Prop, ∀ q : C, capacity q=𝟙 → ∀ k,
      fires p q false k ↔ D (fun n => journey p q (k+n)) := by
  rintro ⟨D,h⟩
  obtain ⟨hc,he,hf,hn⟩ := restart_conflict p
  apply hn
  apply (h _ hc o).mpr
  have eq : (fun n => journey p X (o+n)) = (fun n => journey p ideal (four+n)) := by
    funext n
    rw [TreeN.zero_add,he]
  rw [eq]
  exact (h ideal ideal_unit four).mp hf

end CNNA.PaperECalibration
