import ActivePulse
import ActiveMemory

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
set_option maxHeartbeats 95000
set_option maxRecDepth 4096

def rootDelta := D (U (U R)) R
def branchDelta := D (V (V Q)) Q
def rootSignal := D (S (rootDelta p i)) (rootDelta p i)
def branchSignal := D (T (branchDelta p i)) (branchDelta p i)
local notation "X" => rootSignal p i
local notation "Y" => branchSignal p i

theorem observed_first (x : H) (h : observable p i x) : observable p i (D (T x) x) :=
    observable_diff p i (T x) x (observable_word p i x h [false,false,false]) h

theorem observed_second (x : H) (h : observable p i x) : observable p i (D (S x) x) :=
    observable_diff p i (S x) x (observable_word p i x h [true,true,true]) h

theorem upper_observed : observable p i X :=
    observed_second p i (rootDelta p i) (upper_seed p i R)

theorem lower_observed : observable p i Y :=
    observed_first p i (branchDelta p i) (lower_seed p i Q)

theorem upper_now : M X = Z :=
    (Alternate.dark_iff p i _ _).mpr (RetainedClock.second_read p i _)

theorem lower_now : M Y = Z :=
    (Alternate.dark_iff p i _ _).mpr (RetainedClock.first_read p i _)

theorem upper_energy : 𝟘 < E X := by
    have h := ring_positive p i U (StrictChoice.upper_pair p) R (StarTriangle.cycle p i)
        (Interleave.erased p i) (StrictChoice.upper_pos p i)
    exact residual_positive p R (rootDelta p i) S (second_self p i) (Interleave.flip_three p i)
        h (ring_identity p U (StrictChoice.upper_pair p) R)

theorem lower_energy : 𝟘 < E Y := by
    have hq := ReverseRead.positive p i
    unfold second triple at hq
    have h := ring_positive p i V (StrictChoice.lower_pair p i) Q hq
        (ReverseRead.erased p i) (StrictChoice.lower_pos p i)
    exact residual_positive p Q (branchDelta p i) T (first_self p) (ReverseRead.negative p i)
        h (ring_identity p V (StrictChoice.lower_pair p i) Q)

theorem signal_upper : 𝟘 < E (M (U X)) :=
    active_return p i U (StrictChoice.upper_pair p) R (rootDelta p i) X rfl (upper_now p i)
        (residual_identity p S (second_pair p i) (rootDelta p i))
        (upper_energy p i) (upper_stable p i)

theorem signal_lower : 𝟘 < E (M (V Y)) :=
    active_return p i V (StrictChoice.lower_pair p i) Q (branchDelta p i) Y rfl (lower_now p i)
        (residual_identity p T (StarPeriod.triple_pair p o k) (branchDelta p i))
        (lower_energy p i) (lower_stable p i)

theorem separation : M (V X) = Z ∧ M (U Y) = Z :=
    ⟨lower_blind p i _,upper_blind p i _⟩

theorem opposite :
    J (U X) < J (V X) ∧ J (V Y) < J (U Y) :=
    ⟨StrictChoice.cost_order p i X (separation p i).1 (signal_upper p i),
     StrictChoice.cost_reverse p i Y (separation p i).2 (signal_lower p i)⟩

theorem strict_twins :
    ∃ (j : I) (a b : H), j ≠ i ∧ active p i a ∧ active p i b ∧ E a = E b ∧
        SwitchFutureEquivalence.SameFuture p i a b ∧
        PreferenceMargin.valid p i a 𝟘 [false] ∧ PreferenceMargin.valid p i b 𝟘 [false] ∧
        ∀ w, power p i (run a w) = 𝟙 ∧ power p j (run a w) = 𝟘 ∧
          power p i (run b w) = 𝟘 ∧ power p j (run b w) = 𝟙 := by
    obtain ⟨j,a,b,hj,ha,hb,he,hf,hg,hw⟩ := twins p i X (upper_observed p i)
    have h : PreferenceMargin.valid p i X 𝟘 [false] :=
        (PreferenceMargin.rule p i X []).1.mpr ⟨True.intro,(opposite p i).1⟩
    exact ⟨j,a,b,hj,ha,hb,he,hf,(hg 𝟘 [false]).1.mpr h,(hg 𝟘 [false]).2.mpr h,hw⟩

end CNNA.ActiveResponse
