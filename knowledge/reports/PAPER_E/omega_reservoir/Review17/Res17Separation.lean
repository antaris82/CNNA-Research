import Res17Neighbourhood
import SlowTrigger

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

local notation "δ" => (eps : TreeN → QStar)
local notation "ep" => (fun k : TreeN => ofQ (δ k))
local notation "Q" => ClockCharge.levelSum p (ClockInlet.inlet c.g.second)
local notation "meter₀" => LoadedContact.meter p c
local notation "O₀" => LoadedContact.orbit p c b

theorem modulus (v : F) (k : TreeN) :
    ∃ h : TreeN, TreeN.PathLE k h ∧ v * ep h ≤ ep k := by
    obtain ⟨i,hi⟩ := TreeR.archimedean v
    refine ⟨k+i,TreeN.le_add _ _,?_⟩
    have hu := TreeR.le_trans (TreeR.le_of_lt hi)
        (TreeR.ofQ_le_ofQ (TOField.natCast_le (TreeN.le_of_lt (lt_twoPow i))))
    have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) (k+i))) hu
    rw [mul_comm _ v,mul_comm (ofQ (δ (k+i))),← ofQ_mul,natCast_twoPow_mul_eps_add] at he
    exact he

theorem envelope_nn (m : F) (hm : 𝟘 ≤ m) : 𝟘 ≤ envelope b m := by
    have hq := omegaReal_square_nonneg q
    have ht := times_nn four_nn hq
    have hc : 𝟘 ≤ cap b m :=
        plus_nn (plus_nn ht (plus_nn hq hq))
            (times_nn (plus_nn (omegaReal_square_nonneg f) ht) (times_nn (times_nn four_nn hm) hm))
    exact plus_nn (plus_nn ht (omegaReal_square_nonneg _)) (plus_nn hc hc)

theorem separation (r : F) (k : TreeN) :
    ∃ z : V p, (∀ m : TreeN, E p z + Q m z ≤ ep k) ∧
        let x := A p (loaded p c r 𝟙) z
        E p x = r*r + 𝟙 + E p z ∧ meter₀ x = (r,𝟘) ∧
        (∃ h : TreeN, ∀ j, meter₀ (O₀ x (twoPow (twoPow (s h))+j)) = (𝟘,r)) ∧
        ∀ n : TreeN, (w+w)*(X (O x n)+J (O x n) n) ≤ ep k ∧
            (w+w)*(r*r) ≤ (w+w)*(B p L (O x n)*B p L (O x n)) + ep k := by
    let m := (r*r + 𝟙) + 𝟙
    obtain ⟨h,hk,hv⟩ := modulus (envelope b m) k
    obtain ⟨z,hz,hx,hr,ho⟩ := SlowTrigger.weak_both p c b r h
    let x := A p (loaded p c r 𝟙) z
    have h₀ : Q o z = 𝟘 := by
        unfold ClockCharge.levelSum
        rw [ClockCharge.clock_zero,r181AlgebraZero_rep]
        exact omegaHaarCompletion_pair_zero_right p z
    have he := hz o
    rw [h₀,add_zero] at he
    have hm : E p x ≤ m := by
        rw [show E p x = _ from hx]
        have hl := TreeR.ofQ_le_ofQ (eps_le_eps (K := QStar) (TreeN.zero_le h))
        rw [eps_zero,ofQ_one] at hl
        exact TreeR.add_le_add_left _ (TreeR.le_trans he hl)
    have hh := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left
        (envelope_nn b m (TreeR.le_trans (omegaHaarCompletion_energy_nonneg p x) hm)) he) hv
    refine ⟨z,fun j => TreeR.le_trans (hz j) (TreeR.ofQ_le_ofQ (eps_le_eps hk)),hx,hr,⟨h,ho⟩,?_⟩
    intro n
    obtain ⟨ha,hd⟩ := all_times p c b m r 𝟙 z hm n
    have hl : B p L x = r := congrArg Prod.fst hr
    rw [show B p L (A p (loaded p c r 𝟙) z) = r from hl] at hd
    exact ⟨TreeR.le_trans ha hh,TreeR.le_trans hd (TreeR.add_le_add_left _ hh)⟩

end CNNA.RadiativeBound
