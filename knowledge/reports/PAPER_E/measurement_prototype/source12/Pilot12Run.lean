import Contact12Receiver
import LagSigns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperEPilot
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

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

def blade (p : N) := omegaHaarCompletion_responseStep p X Y
def bias (p : N) (v : H p) := (extract p v).2*(extract p (blade p v)).2
def startPort (p : N) := port p 𝟙 𝟘
def pilot (p : N) := travel (blade p) (startPort p)

theorem port_run (p : N) (k : TreeN) :
    pilot p k = omegaHaarCompletion_responseIterate p X Y k (port p (U).1 (U).2) := by
  induction k with
  | nil => rfl
  | cons j k ih =>
    cases j
    exact congrArg (blade p) ih

theorem signal (p : N) (k : TreeN) : extract p (pilot p k) = z k := by
  rw [port_run,free,extract_port]
  exact r173Rotation_mul_one _

theorem law (p : N) (k : TreeN) :
    bias p (pilot p k) = (z k).2*(z (s k)).2 := by
  change (extract p (pilot p k)).2*(extract p (pilot p (s k))).2 = _
  rw [signal,signal]

def supply (p : N) (g : FFLateralSite) (K : F) (n : TreeN) :=
  watch p g (blade p) (bias p) K (startPort p) n

def readout (g : FFLateralSite) (v : Monitor p (H p)) := lamp p g (atAge p g v.past o)

def switch (x : H p) (d : F) := A p (W p d (step m x)) (W p (𝟙 + -d) x)

theorem full (x : H p) : switch m x 𝟙 = step m x := by
  rw [switch,add_neg_cancel,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

theorem empty (x : H p) : switch m x 𝟘 = x := by
  rw [switch,neg_zero,add_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add]

abbrev Coupled (p : N) := Monitor p (H p) × H p

def tick (x : Coupled p) : Coupled p :=
  match x.1.free with
  | [] => x
  | _::_ =>
    let w := fire g (blade p) (bias p) K x.1
    (w,switch m x.2 (readout g w))

def system (q : C) (n : TreeN) := travel (tick m g K)
  (⟨startPort p,[],load p g n⟩,start m q n)

theorem update (q : C) {n k : TreeN} (hk : lt k n)
    (h : (system m g K q n k).1 = supply p g K n k) :
    system m g K q n (s k) =
    (supply p g K n (s k),switch m (system m g K q n k).2 (readout g (supply p g K n (s k)))) := by
  have hh : (supply p g K n k).free ≠ [] := by
    obtain ⟨r,hr⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt hk)
    rw [TreeN.succ_add,← TreeN.add_succ] at hr
    rw [hr,supply,remains]
    exact List.cons_ne_nil _ _
  change tick m g K (system m g K q n k) = _
  rw [tick,h]
  split
  · contradiction
  rfl

theorem independent (q : C) {n k : TreeN} (hk : L k n) :
    (system m g K q n k).1 = supply p g K n k := by
  induction k with
  | nil => rfl
  | cons j k ih =>
    cases j
    have hh := TreeN.lt_of_succ_le hk
    exact congrArg Prod.fst (update m g K q hh (ih (TreeN.le_of_lt hh)))

end CNNA.PaperEPilot
