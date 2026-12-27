import Phase3_0270.SyncRegister
import Phase3_0024.UnitSign

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.ObservationBoundary

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "T" => SyncOmega.marker
local notation "g" => apparatus
local notation "u" => TreeN.one
local notation "W" => ffDRPProtectedRounds

def history (p : N) (x : H p) (i : Bool) (n : TreeN) : H p :=
  P p (ffDRPRegisterCut g i) (W p g u x n)

theorem marked_history (p : N) (d : F) (i : Bool) (n : TreeN) :
    history p (S p d (T p)) i n = Z p := by
  rw [history, SyncRegister.protected_fixed, omegaHaarCompletion_reminimize_scale,
    SyncRegister.register_dark, omegaHaarCompletion_scale_zeroVector]

theorem marked_read (p : N) (d : F) (n : TreeN) :
    B p (T p) (W p g u (S p d (T p)) n) = d := by
  rw [SyncRegister.protected_fixed, omegaHaarCompletion_pair_scale_right,
    SyncOmega.marker_unit, mul_one]

theorem marked_energy (p : N) (d : F) :
    E p (S p d (T p)) = d*d := by
  rw [omegaHaarCompletion_energy_scale, ← omegaHaarCompletion_pair_self,
    SyncOmega.marker_unit, mul_one]

theorem equal_energy_opposite_marker (p : N) :
    let x := S p (𝟙 : F) (T p)
    let y := S p (-𝟙 : F) (T p)
    E p x = E p y ∧
    history p x = history p y ∧
    ∀ n : TreeN, B p (T p) (W p g u x n) ≠ B p (T p) (W p g u y n) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [marked_energy, marked_energy, neg_mul_neg]
  · funext i n
    rw [marked_history, marked_history]
  · intro n he
    rw [marked_read, marked_read] at he
    have hh := p3x_real_neg_one_lt_one (K := QStar)
    rw [← he] at hh
    exact TreeR.lt_irrefl _ hh

theorem no_history_marker_decoder (p : N) (n : TreeN) :
    ¬ ∃ decode : F → (Bool → TreeN → H p) → F,
      ∀ x : H p, decode (E p x) (history p x) = B p (T p) (W p g u x n) := by
  rintro ⟨decode, hd⟩
  obtain ⟨he, hh, hn⟩ := equal_energy_opposite_marker p
  have hx := hd (S p (𝟙 : F) (T p))
  rw [he, hh, hd] at hx
  exact hn n hx.symm

end CNNA.PaperEPrototype.ObservationBoundary
