import Phase3_0265.Res17Damping

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot loaded)
open CNNA.ContactTreeN (turn)
open CNNA.DurationBound (gap)
open CNNA.Radiative

namespace CNNA.RadiativeBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "H" => bank p c.toPorts
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "Y" => record p c.toPorts
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "Z" => TailLedger.incoming p c.toPorts b
local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "f" => DurationBound.four
local notation "w" => q*q

theorem fixed_price (x : V p) (n : TreeN) : price p c b (O x n) = price p c b x := by
    unfold price cost sensitivity
    rw [pilot_orbit,orbit_energy]

theorem price_nn (x : V p) : 𝟘 ≤ price p c b x := by
    have hu := omegaReal_square_nonneg q
    have ht := times_nn four_nn hu
    exact plus_nn (plus_nn ht (plus_nn hu hu))
        (times_nn (plus_nn (omegaReal_square_nonneg f) ht)
            (times_nn (times_nn four_nn (omegaReal_square_nonneg _))
                (omegaHaarCompletion_energy_nonneg p x)))

theorem integrated (x : V p) (n : TreeN) :
    lyap p c b (O x n) + (w+w)*J (O x n) n ≤ lyap p c b x + price p c b x * Z x n := by
    induction n with
    | nil =>
        change lyap p c b x + (w+w)*𝟘 ≤ lyap p c b x + price p c b x * 𝟘
        rw [mul_zero,mul_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        change lyap p c b (G (O x n)) + (w+w)*J (G (O x n)) (s n) ≤
            lyap p c b x + price p c b x * (Z x n + I (U n x)*I (U n x))
        have hd := damping p c b (O x n)
        rw [fixed_price,same_inlet] at hd
        have hh := TreeR.add_le_add_right ((w+w)*J (O x n) n) hd
        rw [add_right_comm (lyap p c b (O x n))] at hh
        rw [write,add_comm (J (O x n) n),left_distrib,← add_assoc,
            left_distrib (price p c b x),← add_assoc]
        exact TreeR.le_trans hh (TreeR.add_le_add_right _ ih)

theorem amplified (x : V p) (n : TreeN) :
    (w+w)*(X (O x n)+J (O x n) n) ≤ lyap p c b x + price p c b x * Z x n := by
    have ht : w+w ≤ f*w := by
        unfold DurationBound.four
        rw [right_distrib,right_distrib,one_mul]
        exact add_bound (plus_nn (omegaReal_square_nonneg _) (omegaReal_square_nonneg _))
    have he := TreeR.mul_le_mul_of_nonneg_left (active_nonnegative p c.toPorts (O x n)) ht
    rw [mul_comm (X _),mul_comm (X _)] at he
    have hh : (w+w)*X (O x n) ≤ lyap p c b (O x n) :=
        TreeR.le_trans he (add_bound (times_nn (omegaReal_square_nonneg _) (omegaReal_square_nonneg _)))
    rw [left_distrib]
    exact TreeR.le_trans (TreeR.add_le_add_right _ hh) (integrated p c b x n)

theorem remains (x : V p) (n : TreeN) :
    (w+w)*(B p L x * B p L x) ≤ (w+w)*(B p L (O x n)*B p L (O x n)) +
        (lyap p c b x + price p c b x * Z x n) := by
    have ht : 𝟘 ≤ Z x n := by
        cases n with
        | nil => exact TreeR.le_refl _
        | cons h n =>
            cases h
            change 𝟘 ≤ Z x (s n)
            rw [ClockInlet.supply]
            exact plus_nn (omegaReal_square_nonneg _) (ClockCharge.release_nonneg _ _ _ _)
    have hl := add_bound (x := B p L x * B p L x) (plus_nn (active_nonnegative p c.toPorts x) ht)
    rw [← add_assoc,← show B p L (O x n)*B p L (O x n) + X (O x n) + J (O x n) n =
            B p L x * B p L x + X x + Z x n from all_inputs p c b x n,add_assoc] at hl
    have hh := TreeR.mul_le_mul_of_nonneg_left
        (plus_nn (omegaReal_square_nonneg q) (omegaReal_square_nonneg q)) hl
    rw [left_distrib] at hh
    exact TreeR.le_trans hh (TreeR.add_le_add_left _ (amplified p c b x n))

end CNNA.RadiativeBound
