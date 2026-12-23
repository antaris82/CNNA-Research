import Action13Area
import Pilot12Clock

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


def data (k : TreeN) := (system m g K q n k).1.data

theorem data_eq {k : TreeN} (hk : L k n) : data m g K q n k = pilot p k := by
  rw [data,independent m g K q hk,supply,unaltered]
  rfl

theorem on_plane (p : N) (k : TreeN) : pilot p k = port p (z k).1 (z k).2 := by
  rw [port_run,free,turn,r173Rotation_mul_one]

theorem normalized (p : N) (k : TreeN) : E p (pilot p k) = 𝟙 := by
  rw [on_plane,← omegaHaarCompletion_pair_self,port_inner]
  exact phase_unit apparatus.out k

theorem live_oscillator {k : TreeN} (hk : L (s (s k)) n) :
    A p (data m g K q n (s (s k))) (data m g K q n k) =
    W p (T*r234Cos) (data m g K q n (s k)) := by
  have ha := TreeN.le_trans (TreeN.le_succ _) hk
  have hb := TreeN.le_trans (TreeN.le_succ _) ha
  rw [data_eq m g K q n hk,data_eq m g K q n hb,data_eq m g K q n ha,oscillator]

/-- Every active step, irrespective of the level ultimately seen at this contact. -/
theorem live_response {k : TreeN} (hk : Lt k n) :
    let v := data m g K q n k
    let w := data m g K q n (s k)
    E p v = 𝟙 ∧ B p v w = r234Cos ∧ area p v w = h ∧ E p (comm p v) = h*h := by
  dsimp only
  rw [data_eq m g K q n (TreeN.le_of_lt hk),data_eq m g K q n (TreeN.succ_le_of_lt hk)]
  change E p (pilot p k) = 𝟙 ∧ B p (pilot p k) (blade p (pilot p k)) = r234Cos ∧
    area p (pilot p k) (blade p (pilot p k)) = h ∧ E p (comm p (pilot p k)) = h*h
  have hn := normalized p k
  rw [on_plane] at hn ⊢
  rw [step_pair,swept,comm_energy,hn,mul_one,mul_one,mul_one]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem lamp_law {k : TreeN} (hk : Lt k n) :
    let a := extract p (data m g K q n k)
    readout g (system m g K q n (s k)).1 =
      fraction (K*(a.2*((T*h)*a.1 + r234Cos*a.2))) := by
  dsimp only
  rw [data_eq m g K q n (TreeN.le_of_lt hk),signal,weight m g K q hk,
    stimulus,advance apparatus.out,primitive]
  rfl

def sweptBetween (i : TreeN) : TreeN → F
  | [] => 𝟘
  | _::d => sweptBetween i d +
      area p (data m g K q n (i+d)) (data m g K q n (s (i+d)))

theorem accumulated (i d : TreeN) (hk : L (i+d) n) :
    sweptBetween m g K q n i d = num d * h := by
  induction d with
  | nil => exact (zero_mul _).symm
  | cons j d ih =>
    cases j
    change L (i + s d) n at hk
    rw [TreeN.add_succ] at hk
    have hl := TreeN.lt_of_succ_le hk
    change sweptBetween m g K q n i d + _ = num (s d) * h
    rw [ih (TreeN.le_of_lt hl),(live_response m g K q n hl).2.2.1,← TreeN.add_one,
      TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul]

end CNNA.PaperEAction
