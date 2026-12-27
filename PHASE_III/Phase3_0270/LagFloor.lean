import Phase3_0270.Prototype

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

open CNNA.PaperFOutletLimit

def shiftedPair (k : TreeN) : TreeN :=
  if pulse weight (s k) = u ∧ pulse counterWeight k = u then u else o

def five := s (s (s (s (s o))))
def sixSteps := s five

def countFrom (k : TreeN) : TreeN → TreeN
  | [] => o
  | _::n => countFrom k n + shiftedPair (k+n)

def chunks (k : TreeN) : TreeN → TreeN
  | [] => o
  | _::n => chunks k n + countFrom (k+n*sixSteps) sixSteps

theorem delayed_value (p : N) (q : C) (n k : TreeN) (ht : Trace p q n)
    (hk : L (s k) n) :
    shiftedPair k = u ↔ fires p q false (s (s k)) ∧ fires p q true (s k) := by
  rw [coincidence p q n ht _ _ hk (TreeN.le_trans (TreeN.le_succ _) hk),shiftedPair]
  split
  · exact ⟨fun _ => ‹_›,fun _ => rfl⟩
  · constructor
    · intro he
      cases he
    · intro he
      contradiction

theorem hit_lower (k j n : TreeN) (h : L k j) (hb : L j (k+n))
    (hj : shiftedPair j = u) : L u (countFrom k (s n)) := by
  induction n with
  | nil =>
    change L j (k+o) at hb
    rw [TreeN.add_zero] at hb
    have hh := TreeN.le_antisymm h hb
    rw [← hh] at hj
    change L u (o+shiftedPair (k+o))
    rw [TreeN.add_zero,TreeN.zero_add,hj]
    exact TreeN.le_refl _
  | cons d n ih =>
    cases d
    change L j (k+s n) at hb
    change L u (countFrom k (s n) + shiftedPair (k+s n))
    rcases TreeN.eq_or_lt_of_le hb with he|hl
    · rw [← he,hj,TreeN.add_comm]
      exact TreeN.le_add _ _
    · rw [TreeN.add_succ] at hl
      exact TreeN.le_trans (ih (TreeN.le_of_lt_succ hl)) (TreeN.le_add _ _)

theorem one_in_six (k : TreeN) : L u (countFrom k sixSteps) := by
  obtain ⟨j,hk,hj,hb,ha⟩ := CNNA.Latency.switch_within_six true k
  apply hit_lower k j five hk
  · rw [five,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
    exact hj
  · rw [shiftedPair,ite_eq_left (show pulse weight (s j) = u ∧ pulse counterWeight j = u
      from ⟨ha,hb⟩)]

theorem lag_floor (k n : TreeN) : L n (chunks k n) := by
  induction n with
  | nil => exact TreeN.le_refl _
  | cons d n ih =>
    cases d
    change L (s n) (chunks k n + countFrom (k+n*sixSteps) sixSteps)
    rw [← TreeN.add_one]
    exact TreeN.le_trans (TreeN.add_le_add_right u ih)
      (TreeN.add_le_add_left _ (one_in_six _))

theorem observable_lag (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j → ∀ k, L (s k) n →
      (shiftedPair k = u ↔
        fires p (launch p w j) false (s (s k)) ∧ fires p (launch p w j) true (s k)) := by
  obtain ⟨K,hK⟩ := prototype p w hw n
  exact ⟨K,fun j hj k hk => delayed_value p _ _ k (hK j hj) hk⟩

end CNNA.PaperEPrototype
