import Live14Wave
import Link13Experiment
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink
namespace CNNA.PaperELive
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
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN
open CNNA.PaperEHerald (tailAt)
open CNNA.PaperEPadding (mode clock_mono)
open CNNA.PaperERadar (emitted emptySlots)
local notation "two" => TreeN.two
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "ZC" => ((𝟘,𝟘) : C)
local notation "wave" => CNNA.PaperESpace.stream

abbrev Rail := TreeN → C
abbrev Buffer := Rail × Rail
def blank : Buffer := (fun _ => ZC,fun _ => ZC)

def roll (j : TreeN) (y : C) (x : Rail) : Rail
  | [] => y
  | _::k => if L (s k) j then x k else ZC

def encode (p : N) (b : TreeN) (v : C) (x : Buffer) : Buffer :=
  (roll u (writePair p v two) x.1,roll (s (s b)) (writePair p v (s two)) x.2)

def launchPair (b : TreeN) (x : Buffer) : C :=
  let v := x.1 u
  let w := x.2 (s (s b))
  (v.1+w.1,v.2+w.2)

def buffered (p : N) (b : TreeN) (f : TreeN → C) : TreeN → Buffer
  | [] => blank
  | _::t => encode p b (f t) (buffered p b f t)

def charge (x : Rail) : TreeN → F
  | [] => D (x o)
  | _::j => charge x j + D (x (s j))

def waiting (b : TreeN) (x : Buffer) := charge x.1 u + charge x.2 (s (s b))

theorem roll_cost (x : Rail) (v : C) (j : TreeN) :
    charge (roll j v x) j + D (x j) = D v + charge x j := by
  suffices hh : ∀ k, L k j → charge (roll j v x) k + D (x k) = D v + charge x k from
    hh j (TreeN.le_refl j)
  intro k hk
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change L (s k) j at hk
    have hr : roll j v x (s k) = x k := ite_eq_left hk
    change charge (roll j v x) k + D (roll j v x (s k)) + D (x (s k)) =
      D v + (charge x k + D (x (s k)))
    rw [hr,ih (TreeN.le_trans (TreeN.le_succ _) hk),add_assoc]

theorem zero_charge (j : TreeN) : charge (fun _ => ZC) j = 𝟘 := by
  have he : D ZC = 𝟘 := by
    change (𝟘 : F)*𝟘+𝟘*𝟘 = 𝟘
    rw [zero_mul,zero_add]
  induction j with
  | nil => exact he
  | cons c j ih => rw [charge,ih,he,zero_add]

theorem empty_rails (b : TreeN) : waiting b blank = 𝟘 := by
  change charge (fun _ => ZC) u + charge (fun _ => ZC) (s (s b)) = _
  rw [zero_charge,zero_charge,zero_add]

variable (p : N) (b : TreeN) (f : TreeN → C)

theorem port_values (t : TreeN) :
    (∀ j, L j u → (buffered p b f t).1 j = writePair p (line b f t j) two) ∧
    (∀ j, L j (s (s b)) → (buffered p b f t).2 j = writePair p (line b f t j) (s two)) := by
  induction t with
  | nil => exact ⟨fun _ _ => (silent_row p).1.symm,fun _ _ => (silent_row p).2.symm⟩
  | cons c t ih =>
    cases c
    constructor
    · intro j hj
      cases j with
      | nil => rfl
      | cons d j =>
        cases d
        change L (s j) u at hj
        have h := TreeN.le_trans hj (show L u (s (s b)) from TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))
        change (if L (s j) u then (buffered p b f t).1 j else ZC) =
          writePair p (if L (s j) (s (s b)) then line b f t j else ZC) two
        rw [ite_eq_left hj,ite_eq_left h]
        exact ih.1 j (TreeN.le_trans (TreeN.le_succ _) hj)
    · intro j hj
      cases j with
      | nil => rfl
      | cons d j =>
        cases d
        change L (s j) (s (s b)) at hj
        change (if L (s j) (s (s b)) then (buffered p b f t).2 j else ZC) =
          writePair p (if L (s j) (s (s b)) then line b f t j else ZC) (s two)
        rw [ite_eq_left hj,ite_eq_left hj]
        exact ih.2 j (TreeN.le_trans (TreeN.le_succ _) hj)

theorem transmit (t : TreeN) : launchPair b (buffered p b f t) = out p b f t := by
  rw [launchPair,(port_values p b f t).1 _ (TreeN.le_refl _),
    (port_values p b f t).2 _ (TreeN.le_refl _)]
  rfl

end CNNA.PaperELive
