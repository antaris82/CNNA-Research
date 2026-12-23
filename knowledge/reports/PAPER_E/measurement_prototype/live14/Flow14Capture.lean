import Flow14Ledger
import Det14Incoming

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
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

theorem launch_equal (f : TreeN → C) (t : TreeN) :
    cell p r.c (inject r (caught r f t) (f t)) r.z = f t := by
    have e := (input_cone r f t (distance r true)).1
    have h := (input_cone r f t (distance r false)).2
    have h₁ : station r true + -Z (distance r true) = r.z := CNNA.PaperERadar.undo r.z true _
    have h₂ : station r false + Z (distance r false) = r.z := CNNA.PaperERadar.undo r.z false _
    rw [h₁] at e
    rw [h₂] at h
    apply Eq.trans _ (emitted_now r f t)
    unfold cell probe
    rw [CSR.add_zero]
    exact Prod.ext e h

theorem clear_tapped (f : TreeN → C) (t : TreeN) :
    cell p r.c (r.T (caught r f t)) r.z = czero := by
    have h := launch_equal r f t
    rw [inject,read_add,atom_same] at h
    have e := congrArg Prod.fst h
    have w := congrArg Prod.snd h
    change (cell p r.c (r.T (caught r f t)) r.z).1 + (f t).1 = (f t).1 at e
    change (cell p r.c (r.T (caught r f t)) r.z).2 + (f t).2 = (f t).2 at w
    exact Prod.ext (CRing.add_right_cancel (e.trans (zero_add _).symm))
                   (CRing.add_right_cancel (w.trans (zero_add _).symm))

theorem route_pair (x y : H p) (a b : C) (h : cell p r.c (r.T x) r.z = czero)
    (k : cell p r.c (r.T y) r.z = czero) :
    B p (routeStep r a x) (routeStep r b y) = B p x y + (a.1*b.1 + a.2*b.2) := by
    unfold routeStep recordStep ffPairedLateralStep
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,tap_pair]
    exact portPair r x y a b h k

theorem caughtPair (f g : TreeN → C) (t : TreeN) :
    B p (caught r f t) (caught r g t) = packetPair f g t := by
    induction t with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons h t ih =>
        cases h
        rw [caught,caught,route_pair r _ _ _ _ (clear_tapped r f t) (clear_tapped r g t),ih]
        rfl

theorem caught_energy (f : TreeN → C) (t : TreeN) :
    omegaHaarCompletion_energy p (caught r f t) = packetPair f f t :=
    (omegaHaarCompletion_pair_self p _).symm.trans (caughtPair r f f t)

end CNNA.PaperELive
