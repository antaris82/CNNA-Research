import Phase3_0264.LiveDischarge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (control feed stationary)
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "Y" => ffLateralOut p c.g.second
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "D" => TailLedger.incoming p c.toPorts b

def stock (x : V p) : F := B p L x * B p L x + X x

theorem exchange (x : V p) : stock p c (P x) = stock p c x := by
    have hh := congrArg r173RotationNorm (read p c x)
    rw [r173Rotation_norm_mul,
        show r173RotationNorm (ContactTreeN.turn (control p c x)) = 𝟙 from turn_unit _,one_mul] at hh
    change B p L (P x)*B p L (P x) + H (P x)*H (P x) = B p L x*B p L x + H x*H x at hh
    rw [stock,stock,activeEnergy,activeEnergy,← add_assoc,← add_assoc,hh,(preserve p c x).1]

theorem one (x : V p) :
    stock p c (G x) + R (G x) * R (G x) = stock p c x + I x * I x := by
    rw [step,stock,stationary,add_assoc,TailLedger.one_step,← add_assoc,(preserve p c x).2.1]
    exact congrArg (fun y => y + I x * I x) (exchange p c x)

theorem no_rewrite (x : V p) (j : TreeN) :
    B p (Y (s (s j))) (G x) = B p (Y (s j)) x := by
    rw [step,shift_read]
    have hy : B p (Y (s j)) L = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
            (fun he => c.so (congrArg Child.idx he.symm)) (s j) o
    exact untouched p c _ _ hy (cl104_gVU p c.g.second c.k c.lo _) _ (turn_unit _)

theorem permanent (x : V p) (n j : TreeN) :
    B p (Y (s j)) (O x (s n + j)) = R (O x (s n)) := by
    induction j with
    | nil =>
        change B p (Y (s o)) (O x (s n+o)) = _
        rw [TreeN.add_zero]
        rfl
    | cons h j ih =>
        cases h
        change B p (Y (s (s j))) (O x (s n+s j)) = _
        rw [TreeN.add_succ,orbit_succ,no_rewrite,ih]

theorem write (x : V p) (n : TreeN) :
    J (G x) (s n) = J x n + R (G x) * R (G x) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change J (G x) (s n) + B p (Y (s (s n))) (G x) * B p (Y (s (s n))) (G x) =
            (J x n + B p (Y (s n)) x * B p (Y (s n)) x) + _
        rw [ih,no_rewrite,add_right_comm]

theorem same_inlet (x : V p) (n : TreeN) : I (O x n) = I (U n x) := by
    rw [arrival]
    cases n with
    | nil => rfl
    | cons h n =>
        cases h
        exact (TailLedger.slot_read p c.toPorts b x n).symm

theorem all_inputs (x : V p) (n : TreeN) :
    stock p c (O x n) + J (O x n) n = stock p c x + D x n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change stock p c (G (O x n)) + J (G (O x n)) (s n) =
            stock p c x + (D x n + I (U n x)*I (U n x))
        rw [write,add_comm (J (O x n) n),← add_assoc,one,add_right_comm,ih,add_assoc,same_inlet]

end CNNA.Radiative
