import CoupledInlet
import Det14Incoming
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

theorem atomic_dark (a : C) (y : H p) (h : ∀ i, cell p r.c y i = czero) :
    B p (atom p r.c r.z a) y = 𝟘 := by
  have he := test_dark p r.c (fun _ => a) [r.z] y h
  rw [omegaHaarCompletion_pair_comm,CNNA.OmegaCellTreeN.inject,CNNA.OmegaCellTreeN.inject,
    omegaHaarCompletion_add_zero] at he
  exact he

theorem retained_read (x : H p) (a : C) (i : Bool) (k : TreeN) :
    read p r.c i (s k) (routeStep r a x) = read p r.c i k x := by
  let j := station r true
  let l := station r false
  let w := ffLateralOut p (if i then r.c.g.first else r.c.g.second) (s k)
  have darkW : ∀ n, cell p r.c w n = czero := by
    cases i
    · exact old_left_dark p r.c (s k)
    · exact old_right_dark p r.c (s k)
  have h₀ : S p r.c.g w = ffLateralOut p (if i then r.c.g.first else r.c.g.second) (s (s k)) := by
    cases i
    · exact (ff_paired_step_synchronous p r.c.g (s k)).2.2.2
    · exact (ff_paired_step_synchronous p r.c.g (s k)).2.2.1
  have h₁ : B p (tap p r.c j l (inject r x a)) w = B p (inject r x a) w := by
    cases i
    · exact tap_old_left p r.c j l _ k
    · exact tap_old_right p r.c j l _ k
  have h₂ := native_pair r.hh r173Rotation_one_unit r173Rotation_one_unit x w
  rw [fixed_dark r.hh w darkW] at h₂
  unfold PaperECapture.read
  rw [← h₀]
  change B p (S p r.c.g (tap p r.c j l (inject r x a))) (S p r.c.g w) = B p x w
  unfold ffPairedLateralStep
  rw [ff_lateral_limit_pair,ff_lateral_limit_pair,h₁,PaperELive.inject,omegaHaarCompletion_pair_add_left,
    atomic_dark r a w darkW,add_zero,h₂]

theorem signed_history (f : TreeN → C) (i : Bool) (t a : TreeN) :
    read p r.c i a (caught r f (s t+a)) = arrival r (beam r f (s t)) i := by
  induction a with
  | nil =>
    rw [show s t+[] = s t from TreeN.add_zero _]
    exact signed_write r f i t
  | cons h a ih =>
    cases h
    change read p r.c i (s a) (caught r f (s t+s a)) = _
    rw [TreeN.add_succ,caught_step,retained_read,ih]

theorem retained_sum (x : H p) (a : C) (i : Bool) (k t : TreeN) :
    bankOf p r.c i (routeStep r a x) (s k) t = bankOf p r.c i x k t := by
  induction t generalizing k with
  | nil => rfl
  | cons h t ih =>
    rw [PaperECapture.bank,PaperECapture.bank,retained_read,ih]

theorem counted_step (f : TreeN → C) (i : Bool) (t : TreeN) :
    counted r f i (s t) =
       PaperETrain.dose (arrival r (beam r f (s t)) i) + counted r f i t := by
  change PaperETrain.dose (read p r.c i o (caught r f (s t))) +
       bankOf p r.c i (caught r f (s t)) (s o) t = _
  rw [signed_write,caught_step,retained_sum]
  rfl

end CNNA.PaperELive
