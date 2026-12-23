import Flow14Flight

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

def packetPair (f g : TreeN → C) : TreeN → F
  | [] => 𝟘
  | _::t => packetPair f g t + ((f t).1*(g t).1+(f t).2*(g t).2)

private theorem test (a : C) (x : H p) :
    B p (atom p r.c r.z a) x =
    a.1*(cell p r.c x r.z).1 + a.2*(cell p r.c x r.z).2 := by
    have e := inject_test p r.c (fun _ => a) [r.z] x
    rw [CNNA.OmegaCellTreeN.inject,omegaHaarCompletion_pair_add_left,
       CNNA.OmegaCellTreeN.inject,omegaHaarCompletion_pair_zero_left,
       add_zero,pairing,pairing,add_zero] at e
    exact e

theorem portPair (x y : H p) (a b : C) (h : cell p r.c (r.T x) r.z = czero)
    (k : cell p r.c (r.T y) r.z = czero) :
    B p (inject r x a) (inject r y b) = B p x y + (a.1*b.1 + a.2*b.2) := by
    rw [inject,inject,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        native_pair r.hh r173Rotation_one_unit r173Rotation_one_unit,
        omegaHaarCompletion_pair_comm _ (r.T x) (atom p r.c r.z b),
        test,test,test,h,k,atom_same]
    simp only [czero,mul_zero,add_zero,zero_add]

theorem wirePair (f g : TreeN → C) (t : TreeN) :
    B p (beam r f t) (beam r g t) = packetPair f g t := by
    induction t with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons h t ih =>
        cases h
        rw [beam,beam,portPair r _ _ _ _ (clear r f t) (clear r g t),ih]
        rfl

theorem wire_energy (f : TreeN → C) (t : TreeN) :
    omegaHaarCompletion_energy p (beam r f t) = packetPair f f t :=
    (omegaHaarCompletion_pair_self p _).symm.trans (wirePair r f f t)

end CNNA.PaperELive
