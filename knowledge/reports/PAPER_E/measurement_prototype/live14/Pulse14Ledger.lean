import Pulse14Match
import Flow14Ledger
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
set_option maxHeartbeats 480000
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
open CNNA.NullScreen (Lorentz)
open CNNA.PaperERadar (Echo backdate emitted record from_record)
open CNNA.PaperEClock (runAt pauseSum padded_rounds)
open CNNA.PaperEPadding (variableBudget)
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

def sumSlots (w : Coupled p → F) (x : TreeN → Coupled p) : TreeN → F
  | [] => w (x o)
  | _::j => sumSlots w x j + w (x (s j))

def slots (x : TreeN → Coupled p) := sumSlots (fun y => E p y.2) x

theorem single_sum (w : Coupled p → F) (hw : w (PaperELink.idle p) = 𝟘)
    (x : Coupled p) (j : TreeN) :
    sumSlots w (PaperELink.single (PaperELink.idle p) x o) j = w x := by
  induction j with
  | nil => rw [sumSlots,PaperELink.single,ite_eq_left rfl]
  | cons h j ih =>
    cases h
    rw [sumSlots,ih,PaperELink.single,ite_eq_right (TreeN.succ_ne_zero j),hw,add_zero]

theorem shift_prefix (w : Coupled p → F) (x y : TreeN → Coupled p)
    {j : TreeN} (h : ∀ i, L (s i) j → y (s i) = x i) :
    sumSlots w y j + w (x j) = w (y o) + sumSlots w x j := by
  induction j with
  | nil => rfl
  | cons a j ih =>
    cases a
    change sumSlots w y j + w (y (s j)) + w (x (s j)) = w (y o) + (sumSlots w x j + w (x (s j)))
    rw [h j (TreeN.le_refl _),ih (fun i hi =>
      h i (TreeN.le_trans hi (TreeN.le_succ j))),add_assoc]

theorem ledger_turn (w : Coupled p → F) {d : F} (x : TreeN → Coupled p)
    (h : w (debit m g K (x (extra b))) + d = w (x (extra b))) :
    sumSlots w (drained m g K b x) (extra b) + d = sumSlots w x (extra b) := by
  let y := drained m g K b x
  have hh : ∀ i, L (s i) (extra b) → y (s i) = x i := by
    intro i hi
    exact ite_eq_left hi
  have hw := shift_prefix w x y hh
  change w (y o) + d = _ at h
  change sumSlots w y _ + d = _
  rw [← h,← add_assoc,add_comm (sumSlots w y _),add_assoc] at hw
  have he := congrArg (fun a => -w (y o) + a) hw
  simp only [← add_assoc,neg_add_cancel,zero_add] at he
  exact he

theorem zero_body (p : N) : E p (PaperELink.idle p).2 = 𝟘 :=
  (omegaHaarCompletion_pair_self p _).symm.trans (omegaHaarCompletion_pair_zero_left _ _)

theorem source_total (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    let f := fun j => output m g K b (supplyLine m g K q n b j)
    slots (supplyLine m g K q n b t) (extra b) + packetPair f f t =
      (m.charge*m.charge+num n)*D q := by
  dsimp only
  induction t with
  | nil =>
    rw [packetPair,add_zero]
    exact (single_sum (fun x : Coupled p => E p x.2)
      (zero_body p) (system m g K q n o) (extra b)).trans (start_cost m q n)
  | cons h t ih =>
    cases h
    let x := supplyLine m g K q n b t
    let f := fun j => output m g K b (supplyLine m g K q n b j)
    have hh := ledger_turn m g K b (fun y => E p y.2) (d:=D (f t)) x
      (debit_balance m g K q n b hk t)
    change slots (drained m g K b x) (extra b) + (packetPair f f t + D (f t)) = _
    rw [add_comm (packetPair f f t),← add_assoc,slots,hh]
    exact ih

end CNNA.PaperELive
