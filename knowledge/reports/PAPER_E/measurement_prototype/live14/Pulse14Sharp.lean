import Pulse14Turns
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

open CNNA.DotActiveDetector (fraction_zero fraction_one)
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

local notation "atSlot" => rotorAt m g K q n b
local notation "held" => PaperESource.run m q n

def drives (c : Site) (x y : H p) :=
  bank p c x = bank p c y ∧ inlet p c x = inlet p c y

theorem isolated_drive {x y : H p} (hh : drives c x y) : drives c (withdraw c x) y :=
  ⟨(isolated_bank _ _).trans hh.1,(isolated_inlet _ _).trans hh.2⟩

theorem drives_next {x y : H p} (hh : drives c x y) :
    drives c (step m x) (step m y) ∧ tape p c (step m x) o = tape p c (step m y) o := by
  have hc := bank_write m x
  rw [hh.1,hh.2,← bank_write] at hc
  refine ⟨⟨congrArg Prod.fst hc,?_⟩,congrArg Prod.snd hc⟩
  funext j
  rw [stream_step,stream_step,hh.2]

theorem turns_when_driven (hq : capacity q ≠ 𝟘) {i : TreeN} (hi : lt i n)
    (hh : drives c (atSlot i).2 (held (prior cut i))) : (atSlot i).2 ≠ step m (atSlot i).2 := by
  intro hf
  have ht := (drives_next m hh).2
  rw [← hf,rotorAt,no_copy] at ht
  have he := (PaperESource.emitted m q (TreeN.lt_of_le_of_lt (budget i) hi)).symm.trans ht.symm
  have hd : capacity (turn q (prior cut i)) = capacity q := by rw [capacity,turn_norm]; rfl
  rw [he,capacity,r173RotationNorm] at hd
  dsimp only at hd
  rw [zero_mul,zero_add,mul_zero] at hd
  exact hq hd.symm

theorem driven_prefix (hq : capacity q ≠ 𝟘) (hk : 𝟘 < K) (hf : faithful m g K q n b)
    {i : TreeN} (hi : L i n) :
    ofQ (gain i) ≤ K ∧ drives c (atSlot i).2 (held (prior cut i)) := by
  induction i with
  | nil =>
    change ofQ (gain o) ≤ K ∧ drives c (atSlot o).2 (held (prior cut o))
    rw [rotorAt,TreeN.mul_zero]
    exact ⟨by change ofQ 𝟘 ≤ K;rw [ofQ_zero];exact TreeR.le_of_lt hk,⟨rfl,rfl⟩⟩
  | cons h i ih =>
    cases h
    change ofQ (gain (s i)) ≤ K ∧ drives c (atSlot (s i)).2 (held (prior cut (s i)))
    have hh := TreeN.lt_of_succ_le hi
    obtain ⟨hg,hd⟩ := ih (TreeN.le_of_lt hh)
    have hr := ready_turn m g K q n b hh
    have hu := level_at m g K q n b hh
    rw [show gain (s i) = larger (gain i) (PaperEPilot.cost i) from rfl,upper,cost_iff (TreeR.le_of_lt hk),prior_succ,loop_turn]
    refine ⟨⟨hg,?_⟩,?_⟩
    · constructor
      · intro hc
        exact necessary m g K hk hc hr hu (each_turn m g K q n b hf i)
          (turns_when_driven m g K q n b hq hh hd)
      intro hc
      have hz := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hk) (nonpositive hc)
      rwa [mul_zero] at hz
    change drives c (withdraw c (tick m g K (atSlot i)).2) _
    apply isolated_drive
    rw [powered m g K hr,hu]
    cases hc : cut i
    · have hz := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hk) (nonpositive hc)
      rw [mul_zero] at hz
      rw [fraction_zero hz,PaperEPilot.empty]
      exact hd
    have hz := necessary m g K hk hc hr hu (each_turn m g K q n b hf i)
      (turns_when_driven m g K q n b hq hh hd)
    rw [fraction_one hz,PaperEPilot.full]
    exact (drives_next m hd).1

theorem debit_iff_gain (hq : capacity q ≠ 𝟘) (hk : 𝟘 < K) :
    faithful m g K q n b ↔ ofQ (gain n) ≤ K :=
  ⟨fun h => (driven_prefix m g K q n b hq hk h (TreeN.le_refl n)).1,
    fun h t => debit_balance m g K q n b h t⟩

theorem finite_only (hq : capacity q ≠ 𝟘) (hk : 𝟘 < K) (j : TreeN) :
    ∃ k, L j k ∧ ∀ n b, lt k n → ¬ faithful m g K q n b := by
  obtain ⟨k,hl,hc,_,hb⟩ := missed_after K (TreeR.le_of_lt hk) j
  refine ⟨k,hl,fun n b ht hf => ?_⟩
  exact TreeR.not_lt_of_le (((gain_iff n K).mp
    ((debit_iff_gain m g K q n b hq hk).mp hf)).2 k ht |>.1 hc) hb

end CNNA.PaperELive
