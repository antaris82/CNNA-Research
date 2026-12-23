import Action13Pilot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEPrototype
open LocalStar.Rootless.RegisterExistingComplex LocalStar.Rootless.PortBridge
open CNNA.PaperEPilot
namespace CNNA.PaperEAction
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "R" => ffFoilAdjacentCoord o
local notation "T" => omegaRealTwo
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 560000
set_option maxRecDepth 8192

open CNNA.PaperESource (Machine)
open CNNA.SixArm (Site)
open CNNA.PaperETrigger (unaltered)
open CNNA.DotActiveDetector (fraction)

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n : TreeN)

open CNNA.PaperESync (prior)
open CNNA.PaperELagCoding (cut)
open CNNA.SixArm (tape)
open CNNA.NullScreen CNNA.PaperESpace

def row (i : TreeN) := tape p c (system m g K q n (s i)).2 o

theorem row_eq (hg : ofQ (gain n) ≤ K) {i : TreeN} (hi : event m g K q n i) :
    row m g K q n i = turn q (prior cut i) := by
  have hh := ((event_iff m g K q n hg i).mp hi).1
  exact (emits m g K q n hg hh).1 hi.2

def chart (p : N) (v : C) := port p v.1 v.2

theorem packet (hg : ofQ (gain n) ≤ K) {i j : TreeN}
    (hi : event m g K q n i) (hj : event m g K q n j)
    (hr : prior cut j = s (prior cut i)) :
    let x := chart p (row m g K q n i)
    let y := chart p (row m g K q n j)
    E p x = D q ∧ y = blade p x ∧ area p x y = h * D q := by
  dsimp only
  rw [row_eq m g K q n hg hi,row_eq m g K q n hg hj,hr,turn_succ]
  let a := turn q (prior cut i)
  have he : E p (chart p a) = D q := by
    rw [chart,← omegaHaarCompletion_pair_self,port_inner]
    exact turn_norm q _
  have ht : chart p (r173RotationMul R a) = blade p (chart p a) :=
    (port_native_rotor p apparatus a.1 a.2).symm
  rw [ht]
  exact ⟨he,rfl,(swept p _ _).trans (congrArg (fun r => h*r) he)⟩

/-- Count elapsed pilot triangles between time stamps immediately after
    the two contacts. The interval uses the existing observer and metric. -/
theorem stamped (hg : ofQ (gain n) ≤ K) {i j d : TreeN}
    (hi : event m g K q n i) (hj : event m g K q n j) (hd : j = i+d)
    (Λ : Lorentz) (z : R175Coordinates) (x : F) :
    let Z := stamp m g K q n Λ z x
    let a := sweptBetween m g K q n (s i) d
    a = num d*h ∧ a*a = (h*h)*interval (Z i) (Z j) ∧
    h * (metric (delta z (Z j)) (Λ.run CNNA.PaperEClock.unitTime) + -metric (delta z (Z i)) (Λ.run CNNA.PaperEClock.unitTime)) = a := by
  have hv := duration m g K q n hi hj hd hg Λ z x (fun t => num t*h)
    (fun a b => by rw [natR_add,right_distrib])
  dsimp only at hv ⊢
  have hb : L (s i+d) n := by
    rw [TreeN.succ_add,← hd]
    exact TreeN.succ_le_of_lt (((event_iff m g K q n hg j).mp hj).1)
  rw [accumulated m g K q n _ _ hb,hv.1]
  have hw := hv.2
  rw [natR_one,one_mul] at hw
  refine ⟨rfl,?_,hw⟩
  rw [mul_mul_mul_comm,mul_comm (num d * num d)]

end CNNA.PaperEAction
