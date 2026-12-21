import Phase3_0250.CL160ArmVacuum
import Phase3_0204.FoilO6BilateralEnergyObstruction

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "T" => ffLateralLimit
local notation "E" => omegaHaarCompletion_energy

def ffO6VacuumRead (p : N) (g : FFLateralSite) (K : V p → V p) : F :=
    B p (X p g o) (K (X p g o))

theorem ff_o6_vac_read_normalized (p : N) (g : FFLateralSite) :
    ffO6VacuumRead p g id = 𝟙 := ff_o6_lateral_unit p g o

theorem ff_o6_vac_read_adjoint_square_positive (p : N) (g : FFLateralSite)
    (K J : V p → V p) (h : ∀ x y, B p x (J y) = B p (K x) y) :
    𝟘 ≤ ffO6VacuumRead p g (J ∘ K) := by
    change 𝟘 ≤ B p (X p g o) (J (K (X p g o)))
    rw [h,omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg p _

theorem ff_o6_vac_forward_orthogonal (p : N) (g : FFLateralSite) :
    let v := X p g o
    B p v (T p g false v) = 𝟘 ∧ E p (T p g false v) = 𝟙 := by
    dsimp only
    rw [(ff_lateral_limit_arrows p g o).2.1, ← omegaHaarCompletion_pair_self,
        ff_o6_lateral_unit p g (s o)]
    exact ⟨(ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ (by intro h; cases h),rfl⟩

theorem ff_o6_vac_forward_not_on_ray (p : N) (g : FFLateralSite) (c : F) :
    T p g false (X p g o) ≠ S p c (X p g o) := by
    intro h
    have h' := (ff_o6_vac_forward_orthogonal p g).1
    have he := (ff_o6_vac_forward_orthogonal p g).2
    change B p (X p g o) (T p g false (X p g o)) = 𝟘 at h'
    change E p (T p g false (X p g o)) = 𝟙 at he
    rw [h,omegaHaarCompletion_pair_scale_right,ff_o6_lateral_unit,mul_one] at h'
    rw [h,h',omegaHaarCompletion_energy_scale,zero_mul,zero_mul] at he
    have hp : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    rw [← he] at hp
    exact TreeR.lt_irrefl _ hp

theorem ff_o6_vac_two_edge_transport_cost (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) :
    let m := s (s o)
    let v := X p g o
    let H := ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m
    B p (T p g false v) (H (T p g false v)) = r+r ∧ B p v (H v) = r := by
    dsimp only
    rw [(ff_lateral_limit_arrows p g o).2.1,
        ff_o6_taper_energy_level p g r hr (s (s o)) (s o)
            (TreeN.le_of_lt (TreeN.lt_succ_self (s o))),
        (ff_o6_taper_vacuum_energies p g r hr (s (s o))
            (TreeN.lt_of_le_of_lt (TreeN.zero_le (s o)) (TreeN.lt_succ_self (s o)))).1,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ff_o6_lateral_unit,ff_o6_lateral_unit,mul_one,mul_one]
    change ffO6TaperGain r (s (s o)) (s o)+ffO6TaperGain r (s (s o)) o = r+r ∧ r = r
    rw [ff_o6_taper_gain_last,ff_o6_taper_gain_first r _
        (TreeN.lt_of_le_of_lt (TreeN.zero_le (s o)) (TreeN.lt_succ_self (s o)))]
    exact ⟨rfl,rfl⟩

theorem ff_o6_vac_uniform_harmonic_no_lower_bound (p : N) (g : FFLateralSite)
    (r : F) (hr : 𝟘 < r) (K : V p → V p)
    (h : ∀ j, ffO6UniformTransportStep p g K (r+r) (ffLateralIn p g j)) (b : F) :
    ∃ x : V p, E p x = 𝟙 ∧ B p x (K x) < b := by
    apply ff_o6_uniform_transport_no_lower_bound p g K (r+r) _ h b
    have hh := TreeR.add_lt_add_right r hr
    rw [zero_add] at hh
    exact TreeR.lt_trans hr hh

end LocalStar.Rootless
