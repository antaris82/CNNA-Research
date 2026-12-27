import ActiveOpen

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

open CNNA.PreferenceMargin CNNA.UniformFoil
open CNNA.RadiativeStability (dist)
local notation "N" => r85D_energyNorm p
local notation "δ" => (eps : TreeN → QStar)
local notation "abs" => SComplex.absR
local notation "X" => rootSignal p i

theorem one_side (a b d t : F) (hd : 𝟘 < d) :
    a < b ∨ b < a + d + t ∨ b < a + d + -t := by
    have h := TreeR.add_lt_add_right a hd
    rw [zero_add,add_comm d a] at h
    cases TreeR.lt_cotrans b h with
    | inl g => exact Or.inl g
    | inr g =>
        cases TreeR.lt_cotrans (a+d+t) g with
        | inl e => exact Or.inr (Or.inl e)
        | inr e =>
            have m := TreeR.add_lt_add_right (-t) e
            rw [add_assoc,add_neg_cancel,add_zero] at m
            exact Or.inr (Or.inr (TreeR.lt_trans g m))

theorem quadratic (x r : H) (s : F) :
    E (A x (L s r)) = E x + s*s*E r + (s*B x r + s*B x r) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p (L s r) x,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_energy_scale,
        omegaHaarCompletion_pair_scale_right,add_comm (s*B x r) (s*s*E r),add_add_add_comm]

theorem curve_left (x : H) (s : F) :
    leftPower p i (A x (L s X)) = leftPower p i x + s*s*leftPower p i X +
        (s*B (M (U x)) (M (U X)) + s*B (M (U x)) (M (U X))) := by
    have hu := StrictChoice.upper_pair p
    rw [leftPower,EdgeLift.maps_add p U hu,EdgeLift.maps_scale p U hu,M_add,
        scale_mean,quadratic]
    rfl

theorem curve_right (x : H) (s : F) :
    rightPower p i (A x (L s X)) = rightPower p i x := by
    have hv := StrictChoice.lower_pair p i
    rw [rightPower,EdgeLift.maps_add p V hv,EdgeLift.maps_scale p V hv,M_add,
        scale_mean,(separation p i).1,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]
    rfl

theorem resolve (x : H) (s : F) (hs : 𝟘 < s) :
    valid p i x 𝟘 [true] ∨ valid p i (A x (L s X)) 𝟘 [false] ∨
    valid p i (A x (L (-s) X)) 𝟘 [false] := by
    rw [(winning p i _).2,(winning p i _).1,(winning p i _).1,
        curve_right,curve_right,curve_left,curve_left,neg_mul, mul_neg,neg_neg,
        neg_mul,← neg_add]
    exact one_side _ _ _ _ (TreeR.mul_pos (TreeR.mul_pos hs hs) (signal_upper p i))


end CNNA.ActiveResponse
