import Contact12Source
import Long11Test

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.PaperEPrototype CNNA.PaperEClock CNNA.PaperEPadding
open CNNA.PaperETrain CNNA.PaperETemporal LocalStar.Rootless.PortBridge
open CNNA.SixArm (Site)
namespace CNNA.PaperETrigger
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "L" => TreeN.PathLE
local notation "C" => r173RotationCoord
local notation "M" => CNNA.PaperESource.Machine
local notation "W" => ffDRPProtectedRounds
local notation "D" => ffDRPRecordCoordinates
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "G" => apparatus
local notation "V" => CNNA.PaperEActivation.Bench
local notation "A" => CNNA.PaperEActivation.start
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : M p c) (g : FFLateralSite) (K : F) (q : C) (n : TreeN)

def row (p : N) (v : C) (t : TreeN) : C :=
  (fresh p G u v.1 (-v.2) false t,fresh p G u v.1 (-v.2) true t)

def rows (p : N) (v : C) := [row p v o,row p v u,row p v TreeN.two,row p v (s TreeN.two)]

def unpack (c : Site) (g : FFLateralSite) (x : Monitor p (H p)) : TreeN → TreeN → List C
  | [],_ => []
  | _::k,a => unpack c g x k (s a) ++ rows p (forward p c g x a)

theorem decode (hi : 𝟙 ≤ K*capacity q) {h k a : TreeN} (hk : L k n) (ht : L (k+a) h) :
    unpack c g (history m g K q n h (k+a)) k a = program p q k := by
  induction k generalizing a with
  | nil => rfl
  | cons j k ih =>
    cases j
    change L (s k+a) h at ht
    have le := TreeN.lt_of_succ_le hk
    have ok : forward p c g (history m g K q n h (s k+a)) a = turn q k := by
      rcases split_rows m g K q n hi ht with he|hf
      · exact he.2.1
      exact False.elim (TreeN.not_lt_of_le hf.1 le)
    change unpack c g (history m g K q n h (s k+a)) k (s a) ++
      rows p (forward p c g (history m g K q n h (s k+a)) a) = _
    rw [ok,TreeN.succ_add,← TreeN.add_succ,ih (TreeN.le_of_lt le) (by rwa [TreeN.add_succ,← TreeN.succ_add])]
    rfl

def archive := history m g K q n n n

theorem contents (hi : 𝟙 ≤ K*capacity q) :
    unpack c g (archive m g K q n) n o = program p q n := by
  have he := decode m g K q n hi (TreeN.le_refl n) (h:=n) (a:=o)
    (by rw [TreeN.add_zero]; exact TreeN.le_refl _)
  rwa [TreeN.add_zero] at he

def writer (x : Monitor p (H p)) (c : Site) (g : FFLateralSite) (n : TreeN) :=
  W p G u (AutonomousWrites.start p G u (unpack c g x n o))

def streamFrom (x : Monitor p (H p)) (c : Site) (g : FFLateralSite) (n t : TreeN) :=
  (D p G (writer x c g n t) true o,D p G (writer x c g n t) false o)

theorem same_writer (hi : 𝟙 ≤ K*capacity q) :
    writer (archive m g K q n) c g n = state p q n ∧
    streamFrom (archive m g K q n) c g n = CNNA.PaperESpace.stream p q n := by
  unfold writer streamFrom
  simp only [writer,contents m g K q n hi]
  exact ⟨rfl,rfl⟩

def launchFrom (r : Setup p) (x : Monitor p (H p)) (c : Site) (g : FFLateralSite)
    (n : TreeN) (d : TreeN → TreeN) :=
  shifted p r.c r.z (CNNA.PaperEPadding.clock d (tick n))
    (paddedStream d (streamFrom x c g n))

def evolve (r : Setup p) :=
  CNNA.PaperERegeneration.machine p r.c r.g (routed p r.c r.T r.z r.a r.b) r.κ r.K

def initial (r : Setup p) (d : TreeN → TreeN) :=
  A p r.g (launchFrom r (archive m g 𝟙 Q n) c g n d) (variableBudget r.a r.b n d)

theorem unit_gain : (𝟙:F) ≤ 𝟙 * capacity Q := by
  rw [ideal_unit,one_mul]; exact TreeR.le_refl _

theorem common_state (r : Setup p) (d : TreeN → TreeN) :
    travel (evolve r) (initial m g n r d) = runAt r n d := by
  rw [initial,launchFrom,(same_writer m g 𝟙 Q n unit_gain).2]
  rfl

end CNNA.PaperETrigger
