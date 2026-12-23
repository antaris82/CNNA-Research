import Rot13Sense
import Rot13Readout

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open CNNA.PaperEPilot CNNA.PaperESource CNNA.PaperESync CNNA.PaperELagCoding
open CNNA.SixArm (Site tape)

local notation "lt" => TreeN.PathLT
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n : TreeN)

/-- Tape head after a raw pilot contact. It can be an old entry at a dark contact. -/
def head (t : TreeN) := tape p c (system m g K q n (s t)).2 o

theorem pulse_at (hk : ofQ (gain n) ≤ K) {t i : TreeN} (ht : lt t n)
    (hi : Accepted cut i t) :
    fresh g (system m g K q n (s t)) ∧ head m g K q n t = turn q i := by
  have hh := (iff_cut m g K q n hk ht).mpr hi.1
  refine ⟨hh,?_⟩
  rw [← hi.2]
  exact (emits m g K q n hk ht).1 hh

theorem actual_test (hk : ofQ (gain n) ≤ K) {t i : TreeN} (ht : lt t n)
    (hi : Accepted cut i t) (d : C) (a : TreeN) :
    let x := plane p (head m g K q n t)
    let v := reading p q i a
    G*P p x (test p d x) = d.1*v.y2+d.2*v.y3 := by
  rw [(pulse_at m g K q n hk ht hi).2]
  exact test_read p q d i a

theorem actual_screen (hk : ofQ (gain n) ≤ K) {t i : TreeN} (ht : lt t n)
    (hi : Accepted cut i t) :
    point (head m g K q n t) = state p q i := by
  rw [(pulse_at m g K q n hk ht hi).2,state,read_journey]

/-- Consecutive emissions, with no restriction on the intervening raw duration. -/
theorem next_pulse (hk : ofQ (gain n) ≤ K) {t b i : TreeN} (ht : lt t n) (hb : lt b n)
    (hi : Accepted cut i t) (hj : Accepted cut (s i) b) :
    let x := head m g K q n t
    let y := head m g K q n b
    U p A B (plane p x) = plane p y ∧
    move rotor ray ray (fixed_ray O rotor_unit) (point x) = point y ∧
    oriented p (plane p x) (plane p y) = O.2*D q := by
  rw [(pulse_at m g K q n hk ht hi).2,(pulse_at m g K q n hk hb hj).2,turn_succ]
  refine ⟨on_plane _ _,screen_step _ _ _,?_⟩
  rw [← on_plane,signed_step,turn_norm]

theorem covariant_sense (hk : ofQ (gain n) ≤ K) {t b i : TreeN} (ht : lt t n) (hb : lt b n)
    (hi : Accepted cut i t) (hj : Accepted cut (s i) b) (L : Lorentz) :
    let x := point (head m g K q n t)
    let y := point (head m g K q n b)
    pair (L.run ray) (NullScreen.map L ray (move quarter ray ray quarter_ray x))
      (NullScreen.map L ray y) = O.2*D q := by
  dsimp only
  rw [pair_map,point_J p,J_plane,read_plane,pair_point]
  have hh := (next_pulse m g K q n hk ht hb hi hj).2.2
  exact (measure _ _ _).symm.trans hh

end CNNA.PaperERotor
