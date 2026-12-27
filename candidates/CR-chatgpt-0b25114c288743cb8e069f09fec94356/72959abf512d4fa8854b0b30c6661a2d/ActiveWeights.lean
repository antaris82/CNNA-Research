import ActiveOrders
import CriticalSplit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

open CNNA.PreferenceMargin CNNA.SignedResponseRead
local notation "X" => rootSignal p i
local notation "Y" => branchSignal p i

def leftPower (x : H) := E (M (U x))
def rightPower (x : H) := E (M (V x))
def mix (a b : F) := A (L a X) (L b Y)

theorem scale_mean (s : F) (x : H) : M (L s x) = L s (M x) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [M_self,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,M_self]

theorem separated_reads (a b : F) :
    M (U (mix p i a b)) = L a (M (U X)) ∧ M (V (mix p i a b)) = L b (M (V Y)) := by
    have hu := StrictChoice.upper_pair p
    have hv := StrictChoice.lower_pair p i
    unfold mix
    constructor
    · rw [EdgeLift.maps_add p U hu,EdgeLift.maps_scale p U hu,EdgeLift.maps_scale p U hu,
          M_add,scale_mean,scale_mean,(separation p i).2,omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_add_zero]
    · rw [EdgeLift.maps_add p V hv,EdgeLift.maps_scale p V hv,EdgeLift.maps_scale p V hv,
          M_add,scale_mean,scale_mean,(separation p i).1,omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_zero_add]

theorem direct (x : H) : value p i x = leftPower p i x + -rightPower p i x := by
    rw [value,score,parent_read,child_read]
    rfl

theorem winning (x : H) :
    (valid p i x 𝟘 [false] ↔ rightPower p i x < leftPower p i x) ∧
    (valid p i x 𝟘 [true] ↔ leftPower p i x < rightPower p i x) := by
    let a := leftPower p i x
    let b := rightPower p i x
    have h : value p i x + b = a := by
        rw [direct,add_assoc,neg_add_cancel,add_zero]
    constructor
    · change (True ∧ 𝟘 < value p i x) ↔ b < a
      constructor
      · intro hx
        have g := TreeR.add_lt_add_right b hx.2
        rwa [zero_add,h] at g
      · intro hx
        have g := TreeR.add_lt_add_right (-b) hx
        rw [add_neg_cancel] at g
        exact ⟨True.intro,by rw [direct];exact g⟩
    · change (True ∧ value p i x + 𝟘 < 𝟘) ↔ a < b
      rw [add_zero]
      constructor
      · intro hx
        have g := TreeR.add_lt_add_right b hx.2
        rwa [h,zero_add] at g
      · intro hx
        have g := TreeR.add_lt_add_right (-b) hx
        rw [add_neg_cancel] at g
        refine ⟨True.intro,?_⟩
        rw [direct]
        exact g

def gain := leftPower p i X * rightPower p i Y

def prepare (a b : F) := mix p i (r84C_sqrtR (a * rightPower p i Y))
    (r84C_sqrtR (b * leftPower p i X))

theorem gain_pos : 𝟘 < gain p i := TreeR.mul_pos (signal_upper p i) (signal_lower p i)

theorem sector (a b : F) : observable p i (prepare p i a b) ∧ M (prepare p i a b) = Z := by
    refine ⟨observable_mix p i X Y (upper_observed p i) (lower_observed p i) _ _,?_⟩
    unfold prepare mix
    rw [M_add,scale_mean,scale_mean,upper_now,lower_now,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]

theorem distribution (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) :
    leftPower p i (prepare p i a b) = gain p i * a ∧
    rightPower p i (prepare p i a b) = gain p i * b := by
    have h₁ := TreeR.mul_le_mul_of_nonneg_left ha (TreeR.le_of_lt (signal_lower p i))
    have h₂ := TreeR.mul_le_mul_of_nonneg_left hb (TreeR.le_of_lt (signal_upper p i))
    rw [mul_zero] at h₁ h₂
    change 𝟘 ≤ a * rightPower p i Y at h₁
    change 𝟘 ≤ b * leftPower p i X at h₂
    have e (z w t : F) : z*w*t = t*w*z := by
        rw [mul_comm (z*w),mul_comm z,← mul_assoc]
    constructor
    · unfold prepare gain
      rw [leftPower,(separated_reads p i _ _).1,omegaHaarCompletion_energy_scale,
          r84C_sqrtR_square _ h₁,e]
      rfl
    · unfold prepare gain
      rw [rightPower,(separated_reads p i _ _).2,omegaHaarCompletion_energy_scale,
          r84C_sqrtR_square _ h₂,mul_assoc b,mul_comm b]
      rfl

end CNNA.ActiveResponse
