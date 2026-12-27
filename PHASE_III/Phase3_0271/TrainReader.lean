import Phase3_0271.TrainModes

/-!
One fixed lead mode on each arm suffices. The reader is a mathematical
functional on its entire local time series, with no reset or feedback.
Summation starts at writer round zero, independent of flight distance.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperETrain

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "L" => TreeN.PathLE
local notation "D" => ffDRPRecordCoordinates
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "T" => ffDRPStoredTrain
local notation "Cut" => ffDRPRegisterCut
local notation "G" => ffDRPRecordGain g u

variable (p : N) (q : C)

def dose (x : F) := x*x*(𝟙+𝟙)

def integrate (n : TreeN) (i : Bool) (j : TreeN) : TreeN → F
  | [] => 𝟘
  | _::t => dose (PacketAge.sample p g (state p q n (s t)) i j) + integrate n i j t

private theorem next (n t : TreeN) :
    ∃ ys xs zs : List C, ∃ v : C,
      state p q n t = A p (AutonomousWrites.start p g u ys) (T p g two xs) ∧
      state p q n (s t) = A p (AutonomousWrites.start p g u zs) (T p g two (v::xs)) := by
  obtain ⟨ys,xs,hx⟩ := at_all_times p q n t
  have ht : state p q n (s t) = ffDRPProtectedRound p g u (state p q n t) := rfl
  cases ys with
  | nil =>
    refine ⟨[],xs,[],(𝟘,𝟘),hx,?_⟩
    rw [ht,hx]
    exact advance_empty p xs
  | cons v ys =>
    refine ⟨v::ys,xs,ys,v,hx,?_⟩
    rw [ht,hx]
    exact AutonomousWrites.advance p g u rfl (TreeN.zero_le u) v ys xs

private theorem cut_balance (xs ys : List C) (i : Bool) :
    E p (P p (Cut g i) (A p (AutonomousWrites.start p g u ys) (T p g two xs))) =
      TrainLedger.ledger i xs := by
  rw [omegaHaarCompletion_reminimize_add,AutonomousWrites.start_dark p g u rfl,
    omegaHaarCompletion_zero_add]
  exact TrainLedger.ledger_exact p g rfl xs i

theorem increment (n t : TreeN) (i : Bool) :
    stock p q n (s t) i = dose (D p g (state p q n (s t)) i o) + stock p q n t i := by
  obtain ⟨ys,xs,zs,v,hx,hy⟩ := next p q n t
  unfold stock
  rw [hx,hy,cut_balance,cut_balance,TrainLedger.ledger,← ff_drp_record_coords_regional,
    omegaHaarCompletion_reminimize_add,AutonomousWrites.start_dark p g u rfl,
    omegaHaarCompletion_zero_add,ff_drp_record_coords_regional]
  have h : D p g (T p g two (v::xs)) i o = MemoryTrain.channel v i :=
    MemoryTrain.read_all p g rfl _ _ _
  rw [h]
  rfl

theorem quiet (n t j : TreeN) (i : Bool) :
    D p g (state p q n t) i (j+t) = 𝟘 :=
  (ff_drp_bank_older_coordinate_exact p g rfl u _ t j i).trans (initial_dark p q n j i)

private theorem before_delay (n : TreeN) (i : Bool) (j t : TreeN) (ht : L t j) :
    integrate p q n i j t = 𝟘 := by
  induction t with
  | nil => rfl
  | cons d t ih =>
    cases d
    have h := ih (TreeN.le_trans (TreeN.le_succ t) ht)
    obtain ⟨a,ha⟩ := TreeN.exists_of_le ht
    have hc : D p g (state p q n (s t)) i j = 𝟘 := by
      rw [ha,TreeN.add_comm]
      exact quiet p q n (s t) a i
    rw [integrate,← packet_sample,hc,h,dose,zero_mul,zero_mul,zero_add]

theorem delayed_value (n t : TreeN) (i : Bool) (j : TreeN) :
    PacketAge.sample p g (state p q n (s t + j)) i j =
      D p g (state p q n (s t)) i o := by
  rw [← packet_sample]
  unfold state
  rw [TrainLedger.retained_sample p g rfl,← TreeN.add_zero (s t),
    TrainLedger.retained_sample p g rfl]

/-- At every delayed time, the local sum of squared amplitudes from a
    single fixed mode equals the full original projected energy. -/
theorem delay (n t : TreeN) (i : Bool) (j : TreeN) :
    integrate p q n i j (t+j) = stock p q n t i := by
  induction t with
  | nil =>
    change integrate p q n i j j = stock p q n o i
    rw [before_delay p q n i j j (TreeN.le_refl j),stock,dark,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  | cons d t ih =>
    cases d
    change integrate p q n i j (s t+j) = stock p q n (s t) i
    rw [TreeN.succ_add,increment]
    change dose (PacketAge.sample p g (state p q n (s (t+j))) i j) +
      integrate p q n i j (t+j) = _
    rw [← TreeN.succ_add,delayed_value,ih]

theorem read_crossing {k n : TreeN} (h : L (s k) n) (i e : Bool) (j : TreeN) :
    integrate p q n i j (contact k e + j) = (G+G)*crossing q i e k := by
  rw [delay,measured p q h]

end CNNA.PaperETrain
