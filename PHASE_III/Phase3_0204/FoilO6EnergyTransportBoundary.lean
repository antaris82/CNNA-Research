import Phase3_0204.FoilO6EnergyGaps

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "G" => ffO6TaperGain

private theorem ff_o6_energy_boundary_scale (p : N) (g : FFLateralSite) (r : F)
    (m : TreeN) (a : F) (x : V p) : ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (S p a x) = S p a (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m x) := by
    unfold ffO6SymmetricEnergy
    simp only [ff_o6_weighted_window_scale,omegaHaarCompletion_scale_add]

theorem ff_o6_energy_endpoint_pair (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (j : TreeN) :
    ffO6SymmetricEnergy p g (ffO6TaperWeight r (s j)) (s j) (X p g o) = S p r (X p g o) ∧
        ffO6SymmetricEnergy p g (ffO6TaperWeight r (s j)) (s j) (X p g (s j)) = S p r (X p g (s j)) := by
    constructor
    · rw [ff_o6_taper_energy_level p g r hr (s j) o (TreeN.zero_le _)]
      change S p (G r (s j) o) (X p g o) = _
      rw [ff_o6_taper_gain_first r (s j) (TreeN.zero_lt_succ j)]
    · rw [ff_o6_taper_energy_level p g r hr (s j) (s j) (TreeN.le_refl _)]
      change S p (G r (s j) (s j)+G r (s j) j) (X p g (s j)) = _
      rw [ff_o6_taper_gain_after_last,zero_add,ff_o6_taper_gain_last]

theorem ff_o6_energy_after_window_zero (p : N) (g : FFLateralSite) (r : F) (m : TreeN) :
    ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (X p g (s m)) = Z p := by
    let w := ffO6TaperWeight r m
    have hu : ffO6WeightedWindow p g w false m (X p g (s m)) = Z p :=
        ff_o6_window_outside p g w false m (s m) (TreeN.le_of_lt (TreeN.lt_succ_self m))
    have hd : ffO6WeightedWindow p g w true m (X p g (s m)) = Z p :=
        ff_o6_window_outside p g w true m m (TreeN.le_refl m)
    change ffO6SymmetricEnergy p g w m (X p g (s m)) = _
    rw [ffO6SymmetricEnergy,hu,hd,ff_o6_window_zero,ff_o6_window_zero,omegaHaarCompletion_add_zero]

theorem ff_o6_transport_energy_boundary (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (j : TreeN) :
    let m := s j
    let e := X p g m
    D p (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffLateralLimit p g false e)) (ffLateralLimit p g false (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m e)) = S p (-r) (X p g (s m)) := by
    dsimp only
    rw [(ff_lateral_limit_arrows p g (s j)).2.1,ff_o6_energy_after_window_zero,
        (ff_o6_energy_endpoint_pair p g r hr j).2,ff_lateral_limit_scale,
        (ff_lateral_limit_arrows p g (s j)).2.1]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,zero_add,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]

theorem ff_o6_transport_energy_boundary_square (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (j : TreeN) :
    let m := s j
    let e := X p g m
    E p e = 𝟙 ∧ E p (D p (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffLateralLimit p g false e)) (ffLateralLimit p g false (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m e))) = r*r := by
    dsimp only
    have he (k : TreeN) : E p (X p g k) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g k
    refine ⟨he _,?_⟩
    rw [ff_o6_transport_energy_boundary p g r hr j,omegaHaarCompletion_energy_scale,he,mul_one,neg_mul_neg]

def ffO6EnergyPower (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x : V p) : TreeN → V p
    | [] => x
    | _ :: k => ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffO6EnergyPower p g r m x k)

def ffO6EnergyScalarPower (e : F) : TreeN → F
    | [] => 𝟙
    | _ :: k => ffO6EnergyScalarPower e k * e

theorem ff_o6_energy_power_eigen (p : N) (g : FFLateralSite) (r : F) (m : TreeN)
    (x : V p) (e : F) (hx : ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m x = S p e x) (n : TreeN) :
    ffO6EnergyPower p g r m x n = S p (ffO6EnergyScalarPower e n) x := by
    induction n with
    | nil =>
        change x = S p 𝟙 x
        rw [omegaHaarCompletion_scale_one]
    | cons h n ih =>
        cases h
        change ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffO6EnergyPower p g r m x n) = S p (ffO6EnergyScalarPower e (s n)) x
        rw [ih,ff_o6_energy_boundary_scale,hx,omegaHaarCompletion_scale_mul]
        rfl

theorem ff_o6_energy_endpoint_moments (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (j n : TreeN) :
    B p (X p g o) (ffO6EnergyPower p g r (s j) (X p g o) n) =
        B p (X p g (s j)) (ffO6EnergyPower p g r (s j) (X p g (s j)) n) := by
    obtain ⟨h0,h1⟩ := ff_o6_energy_endpoint_pair p g r hr j
    rw [ff_o6_energy_power_eigen p g r (s j) (X p g o) r h0 n,
        ff_o6_energy_power_eigen p g r (s j) (X p g (s j)) r h1 n,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ff_o6_lateral_unit,ff_o6_lateral_unit]

theorem ff_o6_energy_moment_forecast_split (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (j : TreeN) :
    let m := s j
    let a := X p g o
    let b := X p g m
    (∀ n, B p a (ffO6EnergyPower p g r m a n) = B p b (ffO6EnergyPower p g r m b n)) ∧
        B p (ffLateralLimit p g false a) (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffLateralLimit p g false a)) = r+G r m (s o) ∧
        B p (ffLateralLimit p g false b) (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffLateralLimit p g false b)) = 𝟘 := by
    dsimp only
    refine ⟨ff_o6_energy_endpoint_moments p g r hr j,?_,?_⟩
    · have hle : TreeN.PathLE (s o) (s j) := by
          exact TreeN.succ_le_of_lt (TreeN.zero_lt_succ j)
      rw [(ff_lateral_limit_arrows p g o).2.1,ff_o6_taper_energy_level p g r hr (s j) (s o) hle,
          omegaHaarCompletion_pair_scale_right,ff_o6_lateral_unit,mul_one]
      change G r (s j) (s o)+G r (s j) o = _
      rw [ff_o6_taper_gain_first r (s j) (TreeN.zero_lt_succ j),add_comm]
    · rw [(ff_lateral_limit_arrows p g (s j)).2.1,ff_o6_energy_after_window_zero,
          omegaHaarCompletion_pair_zero_right]

private theorem ff_o6_first_positive_gain (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (j : TreeN) :
    (𝟘 : F) ≤ G r (s j) (s o) := by
        rcases TreeN.lt_or_eq_or_gt (s o) (s j) with ht | hEq | ht
        · rw [← ff_o6_taper_weight_square r hr (s j) (s o) ht]
          have he : E p (X p g o) = 𝟙 := by
              rw [← omegaHaarCompletion_pair_self]
              exact ff_o6_lateral_unit p g o
          have hp := omegaHaarCompletion_energy_nonneg p (S p (ffO6TaperWeight r (s j) (s o)) (X p g o))
          rw [omegaHaarCompletion_energy_scale,he,mul_one] at hp
          exact hp
        · rw [hEq,ff_o6_taper_gain_after_last]
          exact TreeR.le_refl _
        · exact False.elim (TreeN.not_lt_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ j)) ht)

theorem ff_o6_energy_no_moment_forecast (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 < r) (j : TreeN) :
    let m := s j
    ¬ ∃ decode : (TreeN → F) → F, ∀ x : V p, E p x = 𝟙 →
        decode (fun n => B p x (ffO6EnergyPower p g r m x n)) =
            B p (ffLateralLimit p g false x) (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffLateralLimit p g false x)) := by
    dsimp only
    rintro ⟨f,hf⟩
    let a := X p g o
    let b := X p g (s j)
    have he (k : TreeN) : E p (X p g k) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g k
    obtain ⟨h0,h1,h2⟩ := ff_o6_energy_moment_forecast_split p g r (TreeR.le_of_lt hr) j
    have hab := congrArg f (funext h0)
    rw [hf a (he o),hf b (he (s j)),h1,h2] at hab
    have hg := ff_o6_first_positive_gain p g r (TreeR.le_of_lt hr) j
    have hh := TreeR.add_le_add_left r hg
    rw [add_zero,hab] at hh
    exact TreeR.not_lt_of_le hh hr

theorem ff_o6_energy_forecast_finite_response (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (j l : TreeN) (hl : TreeN.PathLT (s j) l) :
    let m := s j
    let a := X p g o
    let b := X p g m
    let u := r181ResponseEval p (ffWindowDirection p g false l)
    (∀ n, B p a (ffO6EnergyPower p g r m a n) = B p b (ffO6EnergyPower p g r m b n)) ∧
        B p (u a) (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (u a)) = r+G r m (s o) ∧
        B p (u b) (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (u b)) = 𝟘 := by
    dsimp only
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    have h0 : r181ResponseEval p (ffWindowDirection p g false l) (X p g o) = X p g (s o) :=
        ff_buffer_outgoing p g.node g.arity g.out g.inlet hh l o
            (TreeN.lt_of_le_of_lt (TreeN.zero_le (s j)) hl)
    have h1 : r181ResponseEval p (ffWindowDirection p g false l) (X p g (s j)) = X p g (s (s j)) :=
        ff_buffer_outgoing p g.node g.arity g.out g.inlet hh l (s j) hl
    have ho := ff_o6_energy_moment_forecast_split p g r hr j
    dsimp only at ho
    rw [(ff_lateral_limit_arrows p g o).2.1,(ff_lateral_limit_arrows p g (s j)).2.1] at ho
    rw [h0,h1]
    exact ho

theorem ff_o6_energy_approx_forecast_budget (p : N) (g : FFLateralSite) (r eps : F)
    (hr : 𝟘 ≤ r) (j : TreeN) (f : (TreeN → F) → F)
    (hf : ∀ x : V p, E p x = 𝟙 →
      let m := s j
      let y := B p (ffLateralLimit p g false x) (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m (ffLateralLimit p g false x))
      let a := f (fun n => B p x (ffO6EnergyPower p g r m x n))
      a ≤ y + eps ∧ y ≤ a + eps) : r + G r (s j) (s o) ≤ eps + eps := by
    have he (k : TreeN) : E p (X p g k) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g k
    obtain ⟨hm,h0,h1⟩ := ff_o6_energy_moment_forecast_split p g r hr j
    have ha := (hf (X p g o) (he o)).2
    have hb := (hf (X p g (s j)) (he (s j))).1
    rw [h0] at ha
    rw [h1,zero_add] at hb
    have hh := congrArg f (funext hm)
    rw [hh] at ha
    have hn := TreeR.add_le_add_right eps hb
    exact TreeR.le_trans ha hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_energy_endpoint_pair
#print axioms LocalStar.Rootless.ff_o6_energy_after_window_zero
#print axioms LocalStar.Rootless.ff_o6_transport_energy_boundary
#print axioms LocalStar.Rootless.ff_o6_transport_energy_boundary_square
#print axioms LocalStar.Rootless.ff_o6_energy_power_eigen
#print axioms LocalStar.Rootless.ff_o6_energy_endpoint_moments
#print axioms LocalStar.Rootless.ff_o6_energy_moment_forecast_split

#print axioms LocalStar.Rootless.ff_o6_energy_no_moment_forecast

#print axioms LocalStar.Rootless.ff_o6_energy_forecast_finite_response

#print axioms LocalStar.Rootless.ff_o6_energy_approx_forecast_budget
