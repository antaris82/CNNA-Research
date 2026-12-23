import Link13Experiment
import Action13Units
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperELink
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN
open CNNA.PaperEAction (Matching)
open CNNA.PaperERadar (Echo echo_iff)
local notation "len" => CNNA.PaperERadar.distance
local notation "ha" => CNNA.PaperEAction.h
variable {p : N} (r : Setup p) (i : Bool)

theorem nonzero {t : TreeN} (ht : o ≠ t) : num t ≠ 𝟘 := by
  intro hz
  have hx : num t ≤ num o := by rw [natR_zero,hz]; exact TreeR.le_refl _
  exact ht (TreeN.le_antisymm (TreeN.zero_le t) ((TreeR.natR_le_iff _ _).2 hx))

theorem echo_calibration {w : TreeN} (hw : Echo r i w) (hp : o ≠ w)
    (f f' : TreeN → F) (hf : ∀ a b, f (a+b) = f a+f b)
    (hf' : ∀ a b, f' (a+b) = f' a+f' b)
    (he : f (len r i + len r i) = f' (len r i + len r i)) :
    ∀ t, f t = f' t := by
  rw [← (show w = len r i + len r i from (echo_iff r i w).mp hw),PaperEClock.one_factor f hf,PaperEClock.one_factor f' hf',
    PaperEClock.units,PaperEClock.units,mul_comm (f u),mul_comm (f' u)] at he
  have hu := TreeR.mul_left_cancel_of_ne (nonzero hp) he
  intro t
  rw [PaperEClock.one_factor f hf t,PaperEClock.one_factor f' hf' t,hu]

theorem compatibility {w : TreeN} (hw : Echo r i w) (hp : o ≠ w)
    (f : TreeN → F) (hf : ∀ a b, f (a+b) = f a+f b)
    (b : TreeN) (ε α : F) :
    Matching ε (f (divider b)) α ↔
      (ε*num (divider b))*f w = (α*ha)*num (len r i + len r i) := by
  rw [← (show w = len r i + len r i from (echo_iff r i w).mp hw),Matching,PaperEClock.one_factor f hf w,
    PaperEClock.one_factor f hf (divider b),PaperEClock.units,PaperEClock.units,
    mul_comm (f u) (num (divider b)),← mul_assoc,← mul_assoc,
    mul_comm _ (num w),mul_comm (α*ha) (num w)]
  exact ⟨fun h => by rw [h],TreeR.mul_left_cancel_of_ne (nonzero hp)⟩

theorem survives {w : TreeN} (hw : Echo r i w) (b : TreeN)
    {ε σ α γ η : F} (hm : Matching ε (σ*num (divider b)) α) (hi : η*γ = 𝟙)
    (v : F) :
    Matching (η*ε) ((γ*σ)*num (divider b)) α ∧
    CNNA.PaperEAction.length v (γ*σ) w = γ*CNNA.PaperEAction.length v σ (len r i+len r i) ∧
    (η*ε)*CNNA.PaperEAction.length v (γ*σ) w = ε*CNNA.PaperEAction.length v σ w := by
  have hh := CNNA.PaperEAction.dilation hm hi v σ w
  rw [mul_assoc γ,← (show w = len r i + len r i from (echo_iff r i w).mp hw)]
  exact ⟨hh.1,hh.2.2⟩

end CNNA.PaperELink
