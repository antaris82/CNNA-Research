import Clock11Zero
import Clock11Pace
import GateLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.NullScreen CNNA.PaperEScreen

namespace CNNA.PaperEClock
open CNNA.IntrinsicCounter
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "V" => R175Coordinates
local notation "W" => CNNA.PaperEScreen.total q

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

local notation "stamp" => MemoryDuration.stamp
local notation "scale" => MemoryDuration.elapsed
local notation "half" => c109Half

theorem units (τ : F) (j : TreeN) : scale τ j = τ*num j := by
    induction j with
    | nil =>
        change (𝟘 : F) = τ*num o
        rw [natR_zero,mul_zero]
    | cons a j ih =>
        cases a
        change scale τ (s j) = τ * num (s j)
        rw [MemoryDuration.step, ih, ← TreeN.add_one,natR_add,natR_one,left_distrib,mul_one,add_comm]

/-- Every additive change of units is fixed by its value on one machine round. -/
theorem one_factor (f : TreeN → F) (h : ∀ i j, f (i+j) = f i+f j) (t : TreeN) :
    f t = scale (f u) t := by
    induction t with
    | nil =>
        have hh := congrArg (fun y => y + -f o) (h o o)
        rw [TreeN.add_zero,add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hh
        exact hh.symm
    | cons a j ih =>
        cases a
        change f (s j) = scale (f u) (s j)
        rw [MemoryDuration.step,← TreeN.add_one,h,ih,add_comm]

/-- One spatial axis in the marked four-space. The screen convention uses half-null components. -/
theorem same_stamp (B : ResponseCone.Boost) (τ : F) (t : TreeN) :
    let v := ResponseCone.boost B (stamp τ t)
    extractPair ((liftBoost B).run (line 𝟘 (scale τ t))) = (half*v.1,half*v.2) := by
    have hc (x : F) : line 𝟘 x = stokes (half*x) (half*x) 𝟘 := by
        unfold line stokes
        rw [← right_distrib,c109_half_double,one_mul,add_neg_cancel,zero_add]
    dsimp only
    rw [hc,lift_action,extract_stokes]
    dsimp only [ResponseCone.boost,MemoryDuration.stamp]
    rw [← mul_assoc,mul_comm B.u, mul_assoc,← mul_assoc B.v,mul_comm B.v,mul_assoc]

theorem actual_stamp (B : ResponseCone.Boost) (τ : F) {t : TreeN}
    (ht : L t (variableBudget r.a r.b n d)) (i : Bool) :
    let v := ResponseCone.boost B (stamp τ t)
    extractPair ((liftBoost B).run (line 𝟘 (τ * num (ticks (runAt r n d t) i)))) =
        (half*v.1,half*v.2) := by
    dsimp only
    rw [(read_clock r n d ht i).1,← units]
    exact same_stamp B τ t

theorem rest_duration (B : ResponseCone.Boost) (τ : F) (i : Bool)
    {k l : TreeN} (hk : L (k+l) n) :
    let tm := fun j => ResponseCone.boost B (stamp τ (ticks (snapshot r n d i j) i))
    ResponseCone.interval (tm k) (tm (k+l)) = scale τ (span d k l) * scale τ (span d k l) := by
    dsimp only
    rw [ResponseCone.boost_interval,tick_snapshot r n d hk,
        tick_snapshot r n d (TreeN.le_trans (TreeN.le_add k l) hk),rowEnd,rowEnd,
        span_eq,← TreeN.add_assoc]
    simp only [ResponseCone.interval,MemoryDuration.stamp,units]
    rw [natR_add (_+_) _, left_distrib τ, add_comm _ (τ * num (span d k l)),add_assoc (τ * num (span d k l)),add_neg_cancel,add_zero]

theorem calibrated (f : TreeN → F) (h : ∀ i j, f (i+j) = f i+f j)
    (hn : L u n) (Λ : Lorentz) (z : V) (x y : F) {ta tb : TreeN}
    (ha : FirstBank r n d false ta) (hb : FirstBank r n d true tb)
    {k l : TreeN} (hk : L (k+l) n) :
    f u * (fromPilot r n d Λ z x false ta (snapshot r n d false (k+l)) +
    -fromPilot r n d Λ z y true tb (snapshot r n d true k)) = f (span d k l) := by
    rw [pilot_delay r n d hn Λ z x y ha hb,delayed r n d Λ z x y hk,
        one_factor f h (span d k l),units]

end CNNA.PaperEClock
