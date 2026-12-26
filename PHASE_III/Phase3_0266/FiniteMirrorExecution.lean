import Phase3_0266.ExteriorEnergy
import Phase3_0256.CR91d2748cIsometricTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ContactTreeN (turn turn_unit)

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "K" => cl104U p c.g.first c.k

theorem frozen_rank_synthesis (v : F) : IsometricTurns.Synth p (rankWord p c v) := by
    have he : rankWord p c v = r174AmbientRotation p (L o) K (turn v) := funext (rank_intertwine p c v)
    rw [he]
    exact IsometricTurns.rotation p (L o) K (Radiative.frame p c) (turn v) (turn_unit v)

theorem frozen_reverse_synthesis (v : F) : IsometricTurns.Synth p (reverseRankWord p c v) := by
    have he : reverseRankWord p c v = r174AmbientRotation p (L o) K (r173RotationInv (turn v)) :=
        funext (reversed_order_intertwine p c v)
    rw [he]
    exact IsometricTurns.rotation p (L o) K (Radiative.frame p c) _ (r173Rotation_inv_unit _ (turn_unit v))

theorem recovered_adaptive_forward (x : V p) (k : TreeN) :
    ∃ f, MirrorWord.Word p f ∧
      (∀ y, Q p (rankWord p c (recovered p c x) y) (f y) ≤ MarkCoupling.tol k*E p y) ∧
      Q p (Radiative.contact p c x) (f x) ≤ MarkCoupling.tol k*E p x := by
    obtain ⟨f,hf,he⟩ := frozen_rank_synthesis p c (recovered p c x) k
    refine ⟨f,hf,he,?_⟩
    have h := he x
    rw [recovered_rank_execution] at h
    exact h

theorem recovered_adaptive_reverse (x : V p) (k : TreeN) :
    ∃ f, MirrorWord.Word p f ∧
      (∀ y, Q p (reverseRankWord p c (recovered p c x) y) (f y) ≤ MarkCoupling.tol k*E p y) ∧
      Q p (Radiative.undoContact p c x) (f x) ≤ MarkCoupling.tol k*E p x := by
    obtain ⟨f,hf,he⟩ := frozen_reverse_synthesis p c (recovered p c x) k
    refine ⟨f,hf,he,?_⟩
    have h := he x
    rw [recovered_reverse_execution] at h
    exact h

theorem common_mirror_limit_exclusion (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙)
    (hr : 𝟘 < (r+r)*(r+r)) (U : TreeN → V p → V p) (hu : ∀ n, MirrorWord.Word p (U n)) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    ¬ (OmegaHaarCompletionConverges p (fun n => U n x) (Radiative.contact p c x) ∧
       OmegaHaarCompletionConverges p (fun n => U n y) (Radiative.contact p c y)) :=
    common_pair_limit_impossible p c q hq r u t ht hr U (fun n => MirrorWord.pair p (hu n))

end CNNA.IntrinsicContact
