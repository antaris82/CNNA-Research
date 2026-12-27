import Phase3_0271.TrainAddress
import Phase3_0247.CR56640a52PacketAge

/-!
The age observable from the existing packet formalization reads a
single leading mode. For arbitrary states it need not equal the paired
read. On this orbit both constituent amplitudes agree at every time.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open LocalStar.Rootless.CausalRead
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
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Burst" => ffDRPBurstAge
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "Cut" => ffDRPRegisterCut
local notation "T" => ffDRPStoredTrain
local notation "M" => ffDRPRegisterMode

variable (p : N) (q : C)

theorem advance_empty (xs : List C) :
    ffDRPProtectedRound p g u (A p (AutonomousWrites.start p g u []) (T p g two xs)) =
      A p (AutonomousWrites.start p g u []) (T p g two ((𝟘,𝟘)::xs)) := by
  have he : ffDRPProtectedRound p g u (T p g two xs) = T p g (s (s two)) xs :=
    ff_drp_protected_train_advance p g rfl u o xs
  rw [AutonomousWrites.start_empty,omegaHaarCompletion_zero_add,
    he,omegaHaarCompletion_zero_add,
    ffDRPStoredTrain,ffDRPStored,
    omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]

theorem at_all_times (n t : TreeN) :
    ∃ ys xs : List C, state p q n t =
      A p (AutonomousWrites.start p g u ys) (T p g two xs) := by
  induction t with
  | nil =>
    refine ⟨program p q n,[],?_⟩
    rw [ffDRPStoredTrain,omegaHaarCompletion_add_zero]
    rfl
  | cons d t ih =>
    cases d
    obtain ⟨ys,xs,hx⟩ := ih
    change ∃ _, ∃ _, ffDRPProtectedRound p g u (state p q n t) = _
    rw [hx]
    cases ys with
    | nil =>
      refine ⟨[],(𝟘,𝟘)::xs,?_⟩
      exact advance_empty p xs
    | cons v ys =>
      exact ⟨ys,v::xs,AutonomousWrites.advance p g u rfl (TreeN.zero_le u) v ys xs⟩

theorem same_age (j : TreeN) : Burst j = PacketAge.slot j := by
  induction j with
  | nil => rfl
  | cons d j ih =>
    cases d
    change s (s (Burst j)) = PacketAge.slot (s j)
    rw [ih,PacketAge.slot_succ]

def component (x : V p) (i : Bool) (a : TreeN) :=
  B p (M p g i a) (P p (Cut g i) x)

private theorem component_add (x y : V p) (i : Bool) (a : TreeN) :
    component p (A p x y) i a = component p x i a + component p y i a := by
  unfold component
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right]

private theorem balanced (i : Bool) (j k : TreeN) (a b : F) :
    component p (ffDRPStored p g a b (PacketAge.slot k)) i (PacketAge.slot j) =
    component p (ffDRPStored p g a b (PacketAge.slot k)) i (s (PacketAge.slot j)) := by
  have gram : ffCycleGram p (M p g i) :=
    ff_buffer_arm_gram p (ffDRPRegisterLane g i).node (ffDRPRegisterLane g i).arity
      (ffDRPRegisterLane g i).out
  have hr : P p (Cut g i) (ffDRPStored p g a b (PacketAge.slot k)) =
      omegaHaarCompletion_scale p (if i then b else a)
        (ffDRPRegisterPacket p g i (PacketAge.slot k)) := by
    cases i
    · exact (ff_drp_fixed_register_reads p g a b _).1
    · exact (ff_drp_fixed_register_reads p g a b _).2
  unfold component
  rw [hr,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    ffDRPRegisterPacket,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    gram.2 _ _ (PacketAge.slot_not_tail j k),gram.2 _ _ (Ne.symm (PacketAge.slot_not_tail k j)),
    add_zero,zero_add]
  by_cases he : PacketAge.slot j = PacketAge.slot k
  · rw [he,gram.1,gram.1]
  · rw [gram.2 _ _ he,gram.2 _ _ (fun h => he (TreeN.succ_injective h))]

private theorem balanced_train (i : Bool) (j k : TreeN) (xs : List C) :
    component p (T p g (PacketAge.slot k) xs) i (PacketAge.slot j) =
    component p (T p g (PacketAge.slot k) xs) i (s (PacketAge.slot j)) := by
  induction xs generalizing k with
  | nil =>
    unfold component
    rw [ffDRPStoredTrain,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_pair_zero_right,
      omegaHaarCompletion_pair_zero_right]
  | cons v xs ih =>
    rw [ffDRPStoredTrain,component_add,component_add,balanced p i j k,← PacketAge.slot_succ,ih]

theorem equal_modes (n t : TreeN) (i : Bool) (j : TreeN) :
    component p (state p q n t) i (Burst j) =
    component p (state p q n t) i (s (Burst j)) := by
  obtain ⟨ys,xs,hx⟩ := at_all_times p q n t
  rw [hx,same_age]
  unfold component
  rw [omegaHaarCompletion_reminimize_add,AutonomousWrites.start_dark p g u rfl,
    omegaHaarCompletion_zero_add]
  exact balanced_train p i j o xs

theorem one_mode (n t : TreeN) (i : Bool) (j : TreeN) :
    D p g (state p q n t) i j =
      component p (state p q n t) i (Burst j) := by
  have hh : ofQ (eps (K := QStar) u) * (𝟙+𝟙) = 𝟙 := by
    change ofQ (eps (K := QStar) u) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  rw [← ff_drp_record_coords_regional,two_modes]
  change ofQ (eps (K := QStar) u) * (component p (state p q n t) i (Burst j) +
    component p (state p q n t) i (s (Burst j))) = _
  rw [← equal_modes]
  have h (x : F) : x+x = (𝟙+𝟙)*x := by rw [right_distrib,one_mul]
  rw [h,← mul_assoc,hh,one_mul]

theorem packet_sample (n t : TreeN) (i : Bool) (j : TreeN) :
    D p g (state p q n t) i j = PacketAge.sample p g (state p q n t) i j := by
  rw [one_mode,same_age]
  rfl

theorem clock_iff {n : TreeN} (hn : L u n) (hp : 𝟘 < capacity q) (t j : TreeN) :
    let x := state p q n (arrival t)
    (PacketAge.AtAge p g x j ∧
      ∀ a, TreeN.PathLT j a → ∀ i, PacketAge.sample p g x i a = 𝟘) ↔ j = t := by
  have h := clock p q hn hp t j
  unfold Front at h
  simp only [packet_sample] at h
  exact h

end CNNA.PaperETrain
