import Phase3_0265.Res17Tail
import Phase3_0265.SingleWorld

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
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => LoadedContact.pulse p c
local notation "A" => omegaHaarCompletion_add
local notation "M" => omegaHaarCompletion_reminimize
local notation "D" => FullReturn.inletCut c.toPorts
local notation "Z" => omegaHaarCompletion_zero
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

local notation "E" => omegaHaarCompletion_energy
local notation "Y₊" => extend p c
local notation "g" => ClockInlet.inlet c.g.second
local notation "𝓛" => ClockCharge.levelSum p g
local notation "𝓦" => ClockCharge.occupation p g

theorem extended_energy (r u t : F) (z : V p) (d l : TreeN) (hd : d <ₚ l) (n : TreeN) :
    E p (O (Y₊ (Q r u t d) z l) n) = r*r+u*u+t*t + E p (M p (D l) z) := by
    have hh (v : V p) (hv : M p (D l) v = Z p) : B p v (M p (D l) z) = 𝟘 := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,hv,omegaHaarCompletion_pair_zero_left]
    have hm := InfiniteBlocks.private_mode p c c.l c.si
    have ho : B p (Q r u t d) (M p (D l) z) = 𝟘 := by
        simp only [LoadedContact.pulse,LoadedContact.loaded,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_scale_left,hh _ (hm o l),hh _ (hm (s (s o)) l),
            hh (W d) (ff_record_tail_before_age_dark p g l d hd),mul_zero,add_zero]
    rw [orbit_energy,extend,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ho,
        omegaHaarCompletion_pair_comm p (M p (D l) z) (Q r u t d),ho,
        add_zero,zero_add,LoadedContact.input_pair,omegaHaarCompletion_pair_self]

theorem live_clock_read (x : V p) (j : TreeN) :
    𝓦 j x = I (O x (s j)) * I (O x (s j)) := by
    rw [arrival]
    rfl

theorem shifted_clock (x z : V p) (l : TreeN) (hx : ∀ j, l ≤ₚ j → I (O x (s j)) = B p (W j) z)
    (n : TreeN) : 𝓛 (l+n) x + 𝓛 l z = 𝓛 (l+n) z + 𝓛 l x := by
    induction n with
    | nil =>
        change 𝓛 (l+o) x + _ = 𝓛 (l+o) z + _
        rw [TreeN.add_zero,add_comm]
    | cons h n ih =>
        cases h
        have hw : 𝓦 (l+n) x = 𝓦 (l+n) z := by
            rw [live_clock_read p c b x,hx _ (TreeN.le_add l n)]
            rfl
        change 𝓛 (l+s n) x + _ = 𝓛 (l+s n) z + _
        rw [TreeN.add_succ,ClockCharge.level_step,ClockCharge.level_step p g _ z,hw,
            add_right_comm,ih,add_right_comm]

theorem clock_transfer (x z : V p) (l : TreeN) (hx : ∀ j, l ≤ₚ j → I (O x (s j)) = B p (W j) z)
    (hz : ∀ a : F, ∃ n, ∀ m, n ≤ₚ m → a < 𝓛 m z) (a : F) :
    ∃ n, ∀ m, n ≤ₚ m → a < 𝓛 m x := by
    obtain ⟨n,hn⟩ := hz (a + 𝓛 l z)
    refine ⟨l+n,?_⟩
    intro m hm
    have ht := hn m (TreeN.le_trans (TreeN.le_add_left _ _) hm)
    have hu := TreeR.add_le_add_left (𝓛 m z) (ClockCharge.level_nonneg p g l x)
    rw [add_zero] at hu
    have hv := TreeR.lt_of_lt_of_le ht hu
    obtain ⟨i,hi⟩ := TreeN.exists_of_le (TreeN.le_trans (TreeN.le_add _ _) hm)
    rw [hi,← shifted_clock p c b x z l hx i] at hv
    have hw := TreeR.add_lt_add_right (-(𝓛 l z)) hv
    rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hw
    rwa [hi]

end CNNA.Radiative
