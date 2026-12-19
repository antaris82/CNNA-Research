import ChordDriverIsometry

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordLagRecurrence
open ChordFiveCycle ChordDriverIsometry RationalChordSampler PolyId

local notation "O" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode O
local notation "C" => natCast (K := QStar)
local notation "M" => r173RotationMul
local notation "powR" => r240Powers
local notation "X" => PE.var O
local notation "Y" => PE.var (s O)
local notation "U" => PE.var (s (s O))
local notation "W" => PE.var (s (s (s O)))
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem power_add (z : r173RotationCoord) (j k : TreeN) :
    powR z (j+k) = M (powR z j) (powR z k) := by
  induction j with
  | nil =>
      change powR z (O+k) = M r173RotationOne (powR z k)
      rw [TreeN.zero_add]
      change _ = M r173RotationOne _
      rw [r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]
  | cons c j ih =>
      cases c
      change powR z (s j+k) = M (powR z (s j)) (powR z k)
      rw [TreeN.succ_add,r240_power_succ,ih,r240_power_succ,r173Rotation_mul_assoc]

theorem power_unit (z : r173RotationCoord) (hz : r173RotationUnit z) (n : TreeN) :
    r173RotationUnit (powR z n) := by
  induction n with
  | nil => exact r173Rotation_one_unit
  | cons c n ih =>
      cases c
      change r173RotationUnit (powR z (s n))
      rw [r240_power_succ]
      exact r173Rotation_mul_unit z _ hz ih

private theorem recursion_cert :
    polyCheck (X*(X*U + -(Y*W)) + -(Y*(Y*U+X*W)))
      ((X+X)*(X*U + -(Y*W)) + -((X*X+Y*Y)*U)) = true := by decide +kernel

theorem rotate_twice_first (z w : r173RotationCoord) (hu : r173RotationUnit z) :
    (M z (M z w)).1 = (z.1+z.1)*(M z w).1 + -w.1 := by
  have hc : z.1*(z.1*w.1 + -(z.2*w.2)) + -(z.2*(z.2*w.1+z.1*w.2)) =
      (z.1+z.1)*(z.1*w.1 + -(z.2*w.2)) + -((z.1*z.1+z.2*z.2)*w.1) :=
    polyCheck_sound (lookup [z.1,z.2,w.1,w.2]) recursion_cert
  change z.1*z.1+z.2*z.2 = 𝟙 at hu
  rw [hu,one_mul] at hc
  exact hc

def lag : QStar := C cycleBlocks
def rounds (t : QStar) : TreeN := sampleCount reference t
def nativeSteps (t : QStar) : TreeN := rounds t + rounds t
def lagRotation : r173RotationCoord := powR q (cycleRounds+cycleRounds)
def chart (t : QStar) : r173RotationCoord := powR q (nativeSteps t)

theorem lag_nonnegative : (𝟘 : QStar) ≤ lag := TOField.natCast_nonneg _
theorem lag_unit : r173RotationUnit lagRotation := power_unit q q_unit _
theorem rounds_after_lag (t : QStar) (ht : 𝟘 ≤ t) :
    rounds (t+lag) = rounds t + cycleRounds :=
  exact_cycle_at_any_offset t ht

theorem chart_after_lag (t : QStar) (ht : 𝟘 ≤ t) :
    chart (t+lag) = M lagRotation (chart t) := by
  unfold chart nativeSteps lagRotation
  rw [rounds_after_lag t ht]
  have hc : (rounds t+cycleRounds)+(rounds t+cycleRounds) =
      (cycleRounds+cycleRounds)+(rounds t+rounds t) := by
    simp only [TreeN.add_assoc,TreeN.add_comm,TreeN.add_left_comm]
  rw [hc,power_add]

def signedRead (p : N) (c : Child (r248Arity reference)) (t : QStar) : F :=
    (ffFoilAdjacentRead p reference c
      (omegaHaarCompletion_responseIterate p (r249Base p reference)
        (r249Deep p reference (s reference) [c]) (nativeSteps t)
        (point p c r173RotationOne))).1

theorem signedRead_eq (p : N) (c : Child (r248Arity reference)) (t : QStar) :
    signedRead p c t = (chart t).1 := by
  unfold signedRead point
  rw [ff_foil_adjacent_actual_read]
  change (M (chart t) r173RotationOne).1 = _
  rw [r173Rotation_mul_one]

theorem actual_signed_lag_recurrence (p : N) (c : Child (r248Arity reference))
    (t : QStar) (ht : 𝟘 ≤ t) :
    signedRead p c ((t+lag)+lag) =
      (lagRotation.1+lagRotation.1)*signedRead p c (t+lag) + -(signedRead p c t) := by
  have ht' : 𝟘 ≤ t+lag := by
    have he := TOField.add_le_add ht lag_nonnegative
    rwa [zero_add] at he
  rw [signedRead_eq,signedRead_eq,signedRead_eq,chart_after_lag (t+lag) ht',
    chart_after_lag t ht]
  exact rotate_twice_first lagRotation (chart t) lag_unit

def indexedSignedRead (p : N) (c : Child (r248Arity reference)) (n : TreeN) : F :=
    signedRead p c (C n)

theorem indexed_lag_recurrence (p : N) (c : Child (r248Arity reference)) (n : TreeN) :
    indexedSignedRead p c ((n+cycleBlocks)+cycleBlocks) =
      (lagRotation.1+lagRotation.1)*indexedSignedRead p c (n+cycleBlocks) +
        -(indexedSignedRead p c n) := by
  unfold indexedSignedRead
  simp only [TOField.natCast_add]
  exact actual_signed_lag_recurrence p c (C n) (TOField.natCast_nonneg n)

end LocalStar.Rootless.ChordLagRecurrence
