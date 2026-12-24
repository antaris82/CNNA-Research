import Res17Midpoint
import Res17Separation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot loaded)
open CNNA.ContactTreeN (turn)
open CNNA.DurationBound (gap)
open CNNA.Radiative

open LocalStar.Rootless.ResponseDynamics
open LocalStar.Rootless.PaperG.Dynamics

namespace CNNA.ReserveHamilton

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

local notation "i" => TreeN.one
local notation "L₁" => mode p c.g.first c.l i
local notation "Q" => LoadedContact.pulse p c
local notation "M₀" => LoadedContact.orbit p c b

def arm : FFLateralSite :=
    let g := c.g.first
    ⟨g.z,g.height,g.side,g.address,g.arity,c.l,g.out,c.fo⟩

local notation "K" => ClockGeometry.turn p (arm c)
local notation "H₀" => ClockGeometry.graphEnergy p (arm c)

theorem graph (x : V p) :
    hamiltonian p K x (K x) = B p L x*B p L x+B p L₁ x*B p L₁ x := by
    change H₀ x = _
    rw [ClockGeometry.graph_two_ticks]
    change 𝟘+B p L x*B p L x+B p L₁ x*B p L₁ x = _
    rw [zero_add]

theorem spare_fixed (x : V p) (n : TreeN) :
    B p L₁ (O x n) = B p L₁ x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p L₁ (O x (s n)) = _
        rw [orbit_succ,Radiative.step,LoadedContact.stationary]
        exact (Radiative.untouched p c L₁ (O x n)
            (LoadedContact.apart p c (by decide +kernel)) (Radiative.spare p c i)
            _ (ContactTreeN.turn_unit _)).trans ih

theorem ledger (x : V p) (n : TreeN) :
    H₀ (O x n) + X (O x n) + J (O x n) n = H₀ x + X x + Z x n := by
    unfold ClockGeometry.graphEnergy
    rw [graph,graph,spare_fixed,add_right_comm _ (B p L₁ x*B p L₁ x),
        add_right_comm _ (B p L₁ x*B p L₁ x),add_right_comm (B p L x*B p L x),
        add_right_comm _ (B p L₁ x*B p L₁ x)]
    exact congrArg (fun y => y+B p L₁ x*B p L₁ x) (all_inputs p c b x n)

theorem meter_fixed (x : V p) (n : TreeN) : H₀ (M₀ x n) = H₀ x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change H₀ (LoadedContact.step p c b (M₀ x n)) = _
        refine Eq.trans ?_ ih
        unfold ClockGeometry.graphEnergy
        rw [graph,graph]
        exact LoadedContact.transfer p c b (M₀ x n)

theorem pulse_graph (r u v : F) (d : TreeN) :
    H₀ (Q r u v d) = r*r ∧ B p L₁ (Q r u v d) = 𝟘 := by
    have hh := (LoadedContact.initialized p c r u v d).1
    have hx : B p L (Q r u v d) = r := congrArg Prod.fst hh
    have hy : B p L₁ (Q r u v d) = 𝟘 := congrArg Prod.snd hh
    unfold ClockGeometry.graphEnergy
    rw [graph,hx,hy,zero_mul,add_zero]
    exact ⟨rfl,rfl⟩

theorem exact_read (r u v : F) (d n : TreeN) :
    H₀ (O (Q r u v d) (s (s d)+n)) = Midpoint.reserve p c b r u d n v := by
    unfold ClockGeometry.graphEnergy
    rw [graph,spare_fixed,(pulse_graph p c r u v d).2,zero_mul,add_zero]
    rfl

theorem actual_debit (r u v : F) (d n : TreeN) :
    H₀ (O (Q r u v d) (s (s d)+n)) + Midpoint.transfer r u v = H₀ (Q r u v d) ∧
    H₀ (M₀ (Q r u v d) (s (s d)+n)) = H₀ (Q r u v d) := by
    rw [exact_read,meter_fixed,(pulse_graph p c r u v d).1]
    exact ⟨(Midpoint.balance p c b r u v d n).2.2,rfl⟩

theorem bare_control :
    midpoint p K 𝟙 L L₁ ∧ G L = L ∧ L ≠ L₁ := by
    refine ⟨ClockGeometry.turn_contact p (arm c),?_,?_⟩
    · have h := ready p c b 𝟙 𝟘 (s o)
      rw [loaded,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_add_zero] at h
      exact h
    · intro he
      have hh := LoadedContact.apart p c (show o ≠ i by decide +kernel)
      rw [he,LoadedContact.same] at hh
      have ht := TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)
      rw [ofQ_zero,ofQ_one,hh] at ht
      exact TreeR.not_lt_of_le (TreeR.le_refl _) ht

theorem three_runs {W : Type} {join : W → W → W}
    (form : Midpoint.Form W join) (map : V p → W)
    (hj : ∀ x y z, join (join x y) z = join x (join y z))
    (hf : ∀ x y, map (A p x y) = join (map x) (map y))
    (z : W) (r u t e : F) (d n : TreeN) :
    let obs := fun v => Midpoint.quadratic p form map z (Q r u v d)
    let target := fun v => H₀ (O (Q r u v d) (s (s d)+n))
    target 𝟘 ≤ obs 𝟘+e → obs t ≤ target t+e → obs (-t) ≤ target (-t)+e →
        Midpoint.transfer r u t + form.cross
            (map (omegaHaarCompletion_scale p t (ffLateralIn p c.g.second d)))
            (map (omegaHaarCompletion_scale p t (ffLateralIn p c.g.second d))) ≤ e+e := by
    intro obs target h₀ hp hm
    unfold target at h₀ hp hm
    rw [exact_read] at h₀ hp hm
    exact Midpoint.robust p c b form map hj hf z r u t e d n h₀ hp hm

end CNNA.ReserveHamilton
