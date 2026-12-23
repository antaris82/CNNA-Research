import Live14Schedule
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

variable {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
variable (p : N) {k : TreeN}
include h

theorem leading_out (hk : L (s k) n) :
    out p b f (δ+lead (plan a b) k) = writePair p (turn ideal k) two := by
  rcases late_line h (lead (plan a b) k) with hh|⟨j,_,he⟩
  · rw [out,mix,hh,(silent_row p).2,lead_date,← TreeN.add_assoc,
      shift_read_at _ _ (show L u (s (s b)) from TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)),h.rise k hk]
    dsimp only
    rw [add_zero,add_zero]
  exact False.elim (distinct _ _ _ he)

theorem trailing_out (hk : L (s k) n) :
    out p b f (δ+tailAt (plan a b) k) = writePair p (turn ideal k) (s two) := by
  rcases early_line h (tailAt (plan a b) k) with hh|⟨j,_,he⟩
  · rw [out,mix,hh,(silent_row p).1,tail_date,← TreeN.add_assoc,
      shift_read_at _ _ (TreeN.le_refl _),h.rise k hk]
    dsimp only
    rw [zero_add,zero_add]
  exact False.elim (distinct _ _ _ he.symm)

theorem no_overlap (t : TreeN) :
    line b f t u = ZC ∨ line b f t (s (s b)) = ZC := by
  rcases delayed h (show L u (s (s b)) from TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)) t
      with he|⟨i,_,he⟩
  · exact Or.inl he
  rcases delayed h (TreeN.le_refl _) t with hf|⟨j,_,hf⟩
  · exact Or.inr hf
  rw [← lead_date] at he
  rw [← tail_date] at hf
  exact False.elim (distinct _ _ _ (TreeN.add_left_cancel (he.symm.trans hf)))

omit h in
theorem writer_rows (n : TreeN) (hk : L (s k) n) :
    wave p ideal n (s (block k)) = ZC ∧ wave p ideal n (s (s (block k))) = ZC ∧
    wave p ideal n (s (s (s (block k)))) = writePair p (turn ideal k) two ∧
    wave p ideal n (s (s (s (s (block k))))) = writePair p (turn ideal k) (s two) := by
  have ha := CNNA.PaperETrain.contacts p ideal hk false o
  have hb := CNNA.PaperETrain.contacts p ideal hk true o
  dsimp only at ha hb
  simp only [TreeN.add_zero] at ha hb
  exact ⟨Prod.ext hb.1 ha.1,Prod.ext hb.2.1 ha.2.1,
     Prod.ext hb.2.2.1 ha.2.2.1,Prod.ext hb.2.2.2 ha.2.2.2⟩

end CNNA.PaperELive
