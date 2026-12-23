import Link13Read
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperELink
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

def extra : TreeN → TreeN
  | [] => o
  | [_] => u
  | _::_::j => s (extra j)

def divider (b : TreeN) := s (extra b)

theorem shortest (b v : TreeN) : L (period b) (v*four) ↔ L (divider b) v := by
  match b, v with
  | b, [] =>
    change L (period b) (o*four) ↔ L (divider b) o
    rw [TreeN.zero_mul]
    exact ⟨fun h => False.elim (TreeN.not_lt_zero _ (TreeN.lt_of_succ_le h)),
      fun h => False.elim (TreeN.not_lt_zero _ (TreeN.lt_of_succ_le h))⟩
  | [], j::v =>
    cases j
    rw [show (UnitChild.only::v : TreeN) = s v from rfl,TreeN.succ_mul]
    exact ⟨fun _ => TreeN.PathLE.succ_le _ _ (TreeN.zero_le _),fun _ => TreeN.le_add four _⟩
  | [j], [i] =>
    cases j; cases i
    exact (by decide +kernel)
  | [j], i::a::v =>
    cases j; cases i; cases a
    change L (period u) (s (s v)*four) ↔ L (s u) (s (s v))
    rw [TreeN.succ_mul,TreeN.succ_mul,← TreeN.add_assoc]
    exact ⟨fun _ => TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)),
      fun _ => TreeN.le_trans (show L (period u) (four+four) from by decide +kernel)
        (TreeN.le_add _ _)⟩
  | i::j::b, a::v =>
    cases i; cases j; cases a
    change L (period (s (s b))) (s v*four) ↔ L (s (divider b)) (s v)
    have h : period (s (s b)) = four + period b := by
      rw [period,TreeN.succ_add,TreeN.succ_add,TreeN.add_succ,TreeN.add_succ]
      rfl
    rw [h, TreeN.succ_mul]
    constructor
    · exact fun a => TreeN.PathLE.succ_le _ _ ((shortest b v).mp (TreeN.le_of_add_le_add_left a))
    · exact fun a => TreeN.add_le_add_left four ((shortest b v).mpr
        (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le a)))

theorem no_unit (b : TreeN) (hb : L u b) : lt fiveN (period b) := by
  have hh : L (u+u) (b+b) := TreeN.le_trans (TreeN.add_le_add_left u hb) (TreeN.add_le_add_right b hb)
  exact TreeN.lt_of_succ_le (TreeN.add_le_add_left four hh)

def stride (a : TreeN → TreeN) (k : TreeN) := Mx four (TreeN.diff (a k) (a (s k)))
def rate (a : TreeN → TreeN) (b k : TreeN) := divider b * stride a k
def plan (a : TreeN → TreeN) (b : TreeN) := paced (gaps b) (rate a b)

theorem span_plan (a : TreeN → TreeN) (b k : TreeN) :
    span (plan a b) k u = rate a b k := by
  rw [plan,adjust,fixed_span,TreeN.one_mul]
  exact TreeN.le_antisymm (TreeN.maxN_le
    (TreeN.le_trans ((shortest b _).mpr (TreeN.le_refl _))
      (TreeN.mul_le_mul_left _ (TreeN.le_maxN_left _ _))) (TreeN.le_refl _)) (TreeN.le_maxN_right _ _)

local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "block" => CNNA.PaperETrain.tick

theorem leading (a : TreeN → TreeN) (b k : TreeN) :
    lead (plan a b) k = s (s (elapsed (plan a b) (block k))) := by
  have hh := CNNA.PaperEClock.last_only (CNNA.PaperEClock.slack (gaps b) (rate a b)) k
  have hj := CNNA.PaperEPadding.pattern b k
  have h : plan a b (block k) = o := by rw [plan,paced,hh.1,hj.1]; rfl
  have h' : plan a b (s (block k)) = o := by rw [plan,paced,hh.2.1,hj.2.1]; rfl
  change s (s (elapsed (plan a b) (block k)) + plan a b (block k)) + plan a b (s (block k)) = _
  rw [h,h',TreeN.add_zero,TreeN.add_zero]

theorem next_lead (a : TreeN → TreeN) (b k : TreeN) :
    lead (plan a b) (s k) = lead (plan a b) k + rate a b k := by
  have e := span_eq (plan a b) k u
  rw [span_plan,show u = s o from rfl,TreeN.add_succ,TreeN.add_zero] at e
  rw [leading,leading,e,TreeN.succ_add,TreeN.succ_add]

end CNNA.PaperELink
