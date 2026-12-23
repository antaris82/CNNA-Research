import Live14Samples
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

open CNNA.PaperEFront (train shift_read)
open CNNA.PaperEPadding (paddedStream at_tick)
open CNNA.OmegaCellTreeN (cell)
variable {p : N} (r : Setup p)

theorem row_sample (n : TreeN) (d : TreeN → TreeN) (i : Bool)
    {j : TreeN} (hj : L (s j) (block n)) :
    emitted r n d i (s (elapsed d j)) = mode (wave p ideal n (s j)) i := by
  let v := paddedStream d (wave p ideal n)
  have he : L (s (elapsed d j)) (elapsed d (block n)) :=
    TreeN.le_trans (TreeN.le_add (s (elapsed d j)) (d j)) (clock_mono d hj)
  have ht := shift_read r.hh r.z (elapsed d (block n)) v (s (elapsed d j)) 𝟘
  rw [add_zero,CNNA.PaperEFront.source r.hh _ he] at ht
  unfold v at ht
  rw [at_tick] at ht
  exact congrArg (fun x => mode x i) ht

theorem external_dark (n : TreeN) (d : TreeN → TreeN) (i : Bool) (t : TreeN)
    (he : ∀ k, L (s k) n → t ≠ lead d k) (hl : ∀ k, L (s k) n → t ≠ tailAt d k) :
    emitted r n d i (s t) = 𝟘 := by
  rcases CNNA.PaperERadar.classified r n d i t with z|⟨j,hj,hk,hv⟩
  · exact z
  obtain ⟨k,y,hk',hy,eq⟩ := block_of hk
  have hh := writer_rows p n hk'
  rw [hv,eq]
  rw [eq] at hj
  cases y with
  | nil => rw [show block k+[] = block k from TreeN.add_zero _,hh.1];cases i <;> rfl
  | cons c y =>
    cases c
    cases y with
    | nil =>
      rw [show block k+[UnitChild.only] = s (block k) from by
        change block k+s o = _;rw [TreeN.add_succ,TreeN.add_zero],hh.2.1]
      cases i <;> rfl
    | cons c y =>
      cases c
      cases y with
      | nil =>
        change t = elapsed d (block k+s (s o)) at hj
        rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_zero] at hj
        exact False.elim (he k hk' hj)
      | cons c y =>
        cases c
        cases y with
        | nil =>
          change t = elapsed d (block k+s (s (s o))) at hj
          rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero] at hj
          exact False.elim (hl k hk' hj)
        | cons c y =>
          cases c
          exact False.elim (TreeN.not_lt_of_le
            (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _
              (TreeN.PathLE.succ_le _ _ (TreeN.zero_le y))))) hy)

variable {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
include h

theorem waveform (t : TreeN) (i : Bool) :
    mode (out p b f (δ+t)) i = emitted r n (plan a b) i (s t) := by
  have early {k} (hk : L (s k) n) (he : t = lead (plan a b) k) :
      mode (out p b f (δ+t)) i = emitted r n (plan a b) i (s t) := by
    have hu : L (s (s (s (block k)))) (block n) :=
      TreeN.le_trans (TreeN.le_succ _) (CNNA.DotActiveDetector.tick_mono hk)
    rw [he,leading_out h p hk,lead,row_sample r _ _ i hu,(writer_rows p n hk).2.2.1]
  have late {k} (hk : L (s k) n) (he : t = tailAt (plan a b) k) :
      mode (out p b f (δ+t)) i = emitted r n (plan a b) i (s t) := by
    have hu : L (s (s (s (s (block k))))) (block n) := CNNA.DotActiveDetector.tick_mono hk
    rw [he,trailing_out h p hk,tailAt,row_sample r _ _ i hu,(writer_rows p n hk).2.2.2]
  rcases early_line h t with hz|⟨_,hk,he⟩
  · rcases late_line h t with hw|⟨_,hk,he⟩
    · have off {k j} (hj : L j (s (s b))) (hk : L (s k) n)
          (hd : line b f (δ+t) j = ZC) (ht : t = elapsed (plan a b) (block k) + s j) : False := by
        rw [ht,← TreeN.add_assoc,shift_read_at _ _ hj,h.rise k hk] at hd
        have hx : capacity (turn ideal k) = 𝟙 := by rw [capacity,turn_norm]; exact ideal_unit
        rw [hd,capacity,r173RotationNorm] at hx
        dsimp only at hx
        rw [zero_mul,zero_add,mul_zero] at hx
        exact TreeR.lt_irrefl _ (hx ▸ (TreeR.zero_lt_one (K:=QStar)))
      have hs := external_dark r n (plan a b) i t
        (fun k hk he => off (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)) hk hz (he.trans (lead_date _ _ _)))
        (fun k hk he => off (TreeN.le_refl _) hk hw (he.trans (tail_date _ _ _)))
      rw [hs,out,dark_mix b p _ hz hw]
      cases i <;> rfl
    exact late hk he
  exact early hk he

end CNNA.PaperELive
