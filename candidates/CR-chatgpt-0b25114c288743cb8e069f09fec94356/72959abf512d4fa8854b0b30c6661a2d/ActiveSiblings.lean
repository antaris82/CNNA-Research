import ActiveCarrier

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

variable (j : I)
local notation "Y" => y p j

theorem saved (x : H) : B Y (U x) = -(B Y x) := by
    have e := StrictChoice.upper_pair p Y x
    rw [y_flips,omegaHaarCompletion_pair_neg_left] at e
    rw [← e,neg_neg]

theorem retained_sibling (x : H) : B Y (V x) = B Y x := by
    by_cases h : j = i
    · subst j
      have e := StrictChoice.lower_pair p i (y p i) x
      rw [y,second_stays] at e
      exact e
    · have hq (u : H) : B Y u = B Y (D1 p j u) := by
          have e : B (D1 p j Y) u = B Y (D1 p j u) :=
              omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
          rwa [y,d1_mode] at e
      rw [hq (V x),sibling_turn p i j h,hq x]

theorem sibling_fixed : V Y = Y := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    let a := V (V (S w))
    have h : V a = w := second_square p i w
    have e := StrictChoice.lower_pair p i a Y
    rw [h] at e
    rw [e,omegaHaarCompletion_pair_comm p a Y,← retained_sibling p i j a,h,
        omegaHaarCompletion_pair_comm]

theorem sibling_erased : M Y = Z := by
    have h : S Y = Y := by
        unfold second triple
        rw [sibling_fixed,sibling_fixed,sibling_fixed]
    unfold keep MeanProjection.M
    change MeanResponse.mean p (T Y) (S Y) = _
    rw [h,show T Y = G Y from y_first p j]
    unfold MeanResponse.mean MeanResponse.weighted
    rw [omegaHaarCompletion_add_comm]
    exact (MeanResponse.opposite p Y).1

theorem sibling_dark : dark Y := by
    have h := sibling_erased p i j
    refine ⟨h,?_,?_⟩
    · rw [y_flips,Interleave.keep_neg,h,Alternate.neg_zero]
    · rw [sibling_fixed,h]

theorem orthogonal (hne : j ≠ i) : B Y (y p i) = 𝟘 := by
    have g : D1 p j (y p i) = Z := by
        have h := sibling_d1 p i j hne (y p i)
        rwa [y,d1_mode] at h
    have h : B (D1 p j Y) (y p i) = B Y (D1 p j (y p i)) :=
        omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
    rw [g,omegaHaarCompletion_pair_zero_right,y,d1_mode] at h
    exact h

def power (x : H) := B Y x * B Y x

theorem conserved (x : H) (w : List Bool) :
    power p j (run x w) = power p j x := by
    induction w with
    | nil => rfl
    | cons b w ih =>
        cases b
        · change B Y (U (run x w))*B Y (U (run x w)) = _
          rw [saved,neg_mul,mul_neg,neg_neg]
          exact ih
        · change B Y (V (run x w))*B Y (V (run x w)) = _
          rw [retained_sibling]
          exact ih

end CNNA.ActiveResponse
