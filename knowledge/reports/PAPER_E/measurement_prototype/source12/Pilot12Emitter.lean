import Pilot12Run
import Pilot12Gain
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

variable (q : C) (n : TreeN)

theorem bright_or_dark (hk : ofQ (gain n) ≤ K) {t a : TreeN} (ht : L (s t + a) n) :
    atAge p g (supply p g K n (s t+a)).past a =
      if cut t then R p g (s a) else V p g := by
  have hh := TreeN.lt_of_succ_le (TreeN.le_trans (TreeN.le_add (s t) a) ht)
  have hc := ((gain_iff n K).mp hk).2 t hh
  cases h : cut t
  · refine dark g (blade p) (bias p) K p (startPort p) ht ?_
    change K*bias p (pilot p t) ≤ 𝟘
    rw [law]
    exact hc.2 h
  · refine bright g (blade p) (bias p) K p (startPort p) ht ?_
    change 𝟙 ≤ K*bias p (pilot p t)
    rw [law]
    exact hc.1 h

theorem value (hk : ofQ (gain n) ≤ K) {k : TreeN} (ht : lt k n) :
    readout g (supply p g K n (s k)) = if cut k then 𝟙 else 𝟘 := by
  have hh := bright_or_dark (p:=p) g K n hk (t:=k) (a:=o)
    (by rw [TreeN.add_zero]; exact TreeN.succ_le_of_lt ht)
  rw [TreeN.add_zero] at hh
  rw [readout,hh]
  cases cut k
  · exact lamp_ready p g
  exact lamp_record p g _

theorem indexed (hk : ofQ (gain n) ≤ K) {k : TreeN} (ht : L k n) :
    (system m g K q n k).2 = run m q n (prior cut k) := by
  induction k with
  | nil => rfl
  | cons j k ih =>
    cases j
    have hh := TreeN.lt_of_succ_le ht
    have he := TreeN.le_of_lt hh
    change (system m g K q n (s k)).2 = run m q n (prior cut (s k))
    rw [update m g K q hh (independent m g K q he)]
    dsimp only
    rw [ih he,value g K n hk hh,prior_succ]
    cases cut k
    · exact empty m _
    exact full m _

def fresh (v : Coupled p) := readout g v.1 = 𝟙

theorem iff_cut (hk : ofQ (gain n) ≤ K) {k : TreeN} (ht : lt k n) :
    fresh g (system m g K q n (s k)) ↔ cut k = true := by
  rw [fresh,independent m g K q (TreeN.succ_le_of_lt ht),value g K n hk ht]
  cases cut k
  · exact ⟨fun h => False.elim (TreeR.lt_irrefl _ (h ▸ (TreeR.zero_lt_one (K:=QStar)))),
      fun h => False.elim (Bool.false_ne_true h)⟩
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem budget (k : TreeN) : L (prior cut k) k := by
  exact TreeN.le_iff_exists_add _ _ |>.2 ⟨_,(CNNA.PaperESync.split cut k).symm⟩

theorem emits (hk : ofQ (gain n) ≤ K) {k : TreeN} (ht : lt k n) :
    let v := system m g K q n (s k)
    (fresh g v → tape p c v.2 o = turn q (prior cut k)) ∧
    (¬ fresh g v → v.2 = (system m g K q n k).2) := by
  dsimp only
  rw [iff_cut m g K q n hk ht]
  constructor
  · intro h
    rw [indexed m g K q n hk (TreeN.succ_le_of_lt ht),prior_succ,h]
    exact emitted m q (TreeN.lt_of_le_of_lt (budget k) ht)
  · intro h
    rw [indexed m g K q n hk (TreeN.succ_le_of_lt ht),prior_succ,Bool.eq_false_iff.mpr h,
        indexed m g K q n hk (TreeN.le_of_lt ht)]
    rfl

theorem conserved (hk : ofQ (gain n) ≤ K) {k : TreeN} (ht : L k n) :
    let v := system m g K q n k
    E p v.1.data + CNNA.PaperETrigger.balance v.1 + E p v.2 =
      𝟙 + num n*(𝟙+𝟙) + (m.charge*m.charge+num n)*D q := by
  dsimp only
  rw [independent m g K q ht,indexed m g K q n hk ht,CNNA.PaperESource.ledger,supply,stored_cost,unaltered]
  change E p (pilot p k)+_+_ = _
  rw [port_run,port_mass]
  change 𝟙*𝟙+𝟘*𝟘+_+_ = _
  rw [one_mul,zero_mul,add_zero]

end CNNA.PaperEPilot
