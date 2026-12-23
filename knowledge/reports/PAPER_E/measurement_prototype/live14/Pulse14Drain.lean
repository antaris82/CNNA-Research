import Pulse14Rank
import SixArmReadout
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

def withdraw (c : Site) (x : H p) :=
  let v := tape p c x o
  omegaHaarCompletion_difference p x (r169Frame p (ffLateralOut p c.g.first (s o))
      (ffLateralOut p c.g.second (s o)) v.1 v.2)

def debit (x : Coupled p) : Coupled p :=
  let y := tick m g K x
  (y.1,withdraw c y.2)

def drained (b : TreeN) :=
  shiftOnce (debit m g K) (PaperELink.idle p) (extra b)

def output (b : TreeN) (x : TreeN → Coupled p) :=
  tape p c (tick m g K (x (extra b))).2 o

def supplyLine :=
  travel (drained m g K b) (PaperELink.single (PaperELink.idle p) (system m g K q n o) o)

variable (c)
local notation "hx" => ffLateralOut p c.g.first (s o)
local notation "hy" => ffLateralOut p c.g.second (s o)
local notation "extractor" => r169Frame p hx hy

theorem withdrawn (x : H p) : tape p c (withdraw c x) o = (𝟘,𝟘) := by
  change (B p hx _,B p hy _) = _
  simp only [withdraw,tape,omegaHaarCompletion_pair_difference_right,r169Frame_pair_right,
    cl104_gVV,CNNA.SixArm.xy,CNNA.SixArm.yx,mul_zero,mul_one,zero_add,add_zero,add_neg_cancel]

theorem withdrawal_balance (x : H p) :
    E p (withdraw c x) + D (tape p c x o) = E p x := by
  have he : B p (extractor (B p hx x) (B p hy x)) (withdraw c x) = 𝟘 := by
    have hh := withdrawn c x
    have hz : B p hx (withdraw c x) = 𝟘 := congrArg Prod.fst hh
    have hw : B p hy (withdraw c x) = 𝟘 := congrArg Prod.snd hh
    rw [r169Frame_pair_left,hz,hw,mul_zero,mul_zero,add_zero]
  have hb : B p x (extractor (B p hx x) (B p hy x)) = D (tape p c x o) := by
    rw [omegaHaarCompletion_pair_comm,r169Frame_pair_left]
    rfl
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self p x]
  have hh : B p (withdraw c x) (withdraw c x) =
      B p x (withdraw c x) + -B p (extractor (B p hx x) (B p hy x)) (withdraw c x) :=
    omegaHaarCompletion_pair_difference_left _ _ _ _
  rw [hh,he,neg_zero,add_zero,withdraw,omegaHaarCompletion_pair_difference_right]
  change B p x x + -B p x (extractor (B p hx x) (B p hy x)) + _ = _
  rw [hb,add_assoc,neg_add_cancel,add_zero]

theorem isolated (x z : H p) (ha : B p z hx = 𝟘) (hb : B p z hy = 𝟘) :
    B p z (withdraw c x) = B p z x := by
  rw [withdraw,omegaHaarCompletion_pair_difference_right,r169Frame_pair_right,ha,hb,
      mul_zero,mul_zero,add_zero,neg_zero,add_zero]

theorem isolated_bank (x : H p) : bank p c (withdraw c x) = bank p c x :=
  Prod.ext (isolated c x _ (cl104_gUV p c.g.first c.k c.ko _) (cl104_gUV p c.g.second c.k c.lo _))
    (isolated c x _ (cl104_gUV p c.g.first c.l c.fo _) (cl104_gUV p c.g.second c.l c.so _))

theorem isolated_inlet (x : H p) : inlet p c (withdraw c x) = inlet p c x := by
  funext j
  rw [SixArm.incoming_coords,SixArm.incoming_coords]
  have hh := SixArm.other_tape p c o j
  exact Prod.ext (isolated c x _
    ((omegaHaarCompletion_pair_comm _ _ _).trans (SixArm.disjoint_tape p c.g.first o j))
    ((omegaHaarCompletion_pair_comm _ _ _).trans hh.2))
    (isolated c x _ ((omegaHaarCompletion_pair_comm _ _ _).trans hh.1)
     ((omegaHaarCompletion_pair_comm _ _ _).trans (SixArm.disjoint_tape p c.g.second o j)))

end CNNA.PaperELive
