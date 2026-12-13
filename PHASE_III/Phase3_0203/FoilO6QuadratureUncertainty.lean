import Phase3_0201.FoilO6TaperedWindow
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffO6WeightedWindow
local notation "K" => ffO6WeightedWindowBracket
local notation "X" => ffLateralOut

def ffO6Quadrature (p : N) (g : FFLateralSite) (w : TreeN → F) (m : TreeN) (x : H p) : H p :=
    A p (W p g w false m x) (W p g w true m x)

def ffO6SkewQuadrature (p : N) (g : FFLateralSite) (w : TreeN → F) (m : TreeN) (x : H p) : H p :=
    D p (W p g w false m x) (W p g w true m x)

def ffO6SymmetricEnergy (p : N) (g : FFLateralSite) (w : TreeN → F) (m : TreeN) (x : H p) : H p :=
    A p (W p g w true m (W p g w false m x)) (W p g w false m (W p g w true m x))

theorem ff_o6_quadrature_symmetric (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x y : H p) :
    B p (ffO6Quadrature p g w m x) y = B p x (ffO6Quadrature p g w m y) := by
    have h := ff_o6_weighted_window_adjoint p g w m
    unfold ffO6Quadrature
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,h x y,
        omegaHaarCompletion_pair_comm p (W p g w true m x) y,← h y x,
        omegaHaarCompletion_pair_comm p (W p g w false m y) x,add_comm]

theorem ff_o6_skew_quadrature_skew (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) : OmegaHaarSkewOperator p (ffO6SkewQuadrature p g w m) := by
    intro x y
    have h := ff_o6_weighted_window_adjoint p g w m
    unfold ffO6SkewQuadrature
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,h x y,
        omegaHaarCompletion_pair_comm p (W p g w true m x) y,← h y x,
        omegaHaarCompletion_pair_comm p (W p g w false m y) x,neg_add,neg_neg,add_comm]

private theorem ff_o6_adjoint_diagonal (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x : H p) : B p (W p g w false m x) x = B p (W p g w true m x) x := by
    rw [ff_o6_weighted_window_adjoint p g w m,omegaHaarCompletion_pair_comm p x]

theorem ff_o6_skew_quadrature_zero_mean (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x : H p) : B p (ffO6SkewQuadrature p g w m x) x = 𝟘 := by
    rw [ffO6SkewQuadrature,omegaHaarCompletion_pair_difference_left,ff_o6_adjoint_diagonal,add_neg_cancel]

theorem ff_o6_quadrature_pair_exact (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x : H p) (mu : F) :
    B p (D p (ffO6Quadrature p g w m x) (S p mu x)) (ffO6SkewQuadrature p g w m x) =
        B p x (K p g w m x) := by
    have h := ff_o6_weighted_window_adjoint p g w m
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_comm p x (ffO6SkewQuadrature p g w m x),
        ff_o6_skew_quadrature_zero_mean,mul_zero,neg_zero,add_zero]
    unfold ffO6Quadrature ffO6SkewQuadrature ffO6WeightedWindowBracket
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        ← h x (W p g w false m x),
        omegaHaarCompletion_pair_comm p x (W p g w false m (W p g w true m x)),
        h (W p g w true m x) x,
        omegaHaarCompletion_pair_comm p (W p g w true m x) (W p g w false m x)]
    let a := PE.var o
    let b := PE.var TreeN.one
    let c := PE.var (s TreeN.one)
    have hc : polyCheck ((a + -c) + (c + -b)) (a + -b) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [B p (W p g w false m x) (W p g w false m x),
        B p (W p g w true m x) (W p g w true m x),B p (W p g w false m x) (W p g w true m x)]) hc

theorem ff_o6_quadrature_uncertainty (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x : H p) (mu : F) :
    B p x (K p g w m x) * B p x (K p g w m x) ≤
        E p (D p (ffO6Quadrature p g w m x) (S p mu x)) * E p (ffO6SkewQuadrature p g w m x) := by
    have h := r61C_haarPair_cauchySchwarz p
        (D p (ffO6Quadrature p g w m x) (S p mu x)) (ffO6SkewQuadrature p g w m x)
    rw [ff_o6_quadrature_pair_exact,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
    exact h

theorem ff_o6_symmetric_energy_expectation (p : N) (g : FFLateralSite) (w : TreeN → F)
    (m : TreeN) (x : H p) :
    B p x (ffO6SymmetricEnergy p g w m x) = E p (W p g w false m x) + E p (W p g w true m x) := by
    have h := ff_o6_weighted_window_adjoint p g w m
    rw [ffO6SymmetricEnergy,omegaHaarCompletion_pair_add_right,← h x (W p g w false m x),
        omegaHaarCompletion_pair_comm p x (W p g w false m (W p g w true m x)),
        h (W p g w true m x) x,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem ff_o6_taper_vacuum_energies (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) :
    let w := ffO6TaperWeight r m
    let x := X p g o
    ffO6SymmetricEnergy p g w m x = S p r x ∧
    B p (ffO6Quadrature p g w m x) x = 𝟘 ∧
    E p (ffO6Quadrature p g w m x) = r ∧
    E p (ffO6SkewQuadrature p g w m x) = r ∧
    B p x (K p g w m x) = r := by
    dsimp only
    let w := ffO6TaperWeight r m
    let x := X p g o
    let y := X p g (s o)
    let z := omegaHaarCompletion_zero p
    have hu : W p g w false m x = S p (w o) y := ff_o6_window_inside p g w false m o hm
    have hd : W p g w true m y = S p (w o) x := ff_o6_window_inside p g w true m o hm
    have hz : W p g w true m x = z := ff_o6_window_lower_first p g w m
    have hq : ffO6Quadrature p g w m x = S p (w o) y := by
        rw [ffO6Quadrature,hu,hz,omegaHaarCompletion_add_zero]
    have hs : ffO6SkewQuadrature p g w m x = S p (w o) y := by
        rw [ffO6SkewQuadrature,hu,hz]
        apply omegaHaarCompletion_pair_ext p
        intro t
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    have hw : w o * w o = r :=
        (ff_o6_taper_weight_square r hr m o hm).trans (ff_o6_taper_gain_first r m hm)
    have hxy : B p y x = 𝟘 := (ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ (by intro h; cases h)
    have hx : B p x x = 𝟙 := ff_o6_lateral_unit p g o
    have hy : E p y = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g (s o)
    change ffO6SymmetricEnergy p g w m x = S p r x ∧ B p (ffO6Quadrature p g w m x) x = 𝟘 ∧
      E p (ffO6Quadrature p g w m x) = r ∧ E p (ffO6SkewQuadrature p g w m x) = r ∧ B p x (K p g w m x) = r
    constructor
    · rw [ffO6SymmetricEnergy,hu,hz,ff_o6_weighted_window_scale,hd,ff_o6_window_zero,
          omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_mul,hw]
    · rw [hq,hs,omegaHaarCompletion_pair_scale_left,hxy,mul_zero,
          omegaHaarCompletion_energy_scale,hw,hy,mul_one,ff_o6_taper_bracket_first p g r hr m hm,
          omegaHaarCompletion_pair_scale_right,hx,mul_one]
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem ff_o6_taper_vacuum_exact_energy_and_sharp (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) :
    let w := ffO6TaperWeight r m
    let x := X p g o
    let mu := B p (ffO6Quadrature p g w m x) x
    E p x = 𝟙 ∧ E p (D p (ffO6SymmetricEnergy p g w m x) (S p r x)) = 𝟘 ∧
        E p (D p (ffO6Quadrature p g w m x) (S p mu x)) * E p (ffO6SkewQuadrature p g w m x) =
            B p x (K p g w m x) * B p x (K p g w m x) := by
    dsimp only
    obtain ⟨he,hmu,hq,hs,hk⟩ := ff_o6_taper_vacuum_energies p g r hr m hm
    have hu : E p (X p g o) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_o6_lateral_unit p g o
    refine ⟨hu,?_,?_⟩
    · rw [he,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl]
      rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    · rw [hmu,omegaHaarCompletion_scale_zero]
      have hzero (y : H p) : D p y (omegaHaarCompletion_zero p) = y := by
          apply omegaHaarCompletion_pair_ext p
          intro t
          rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
      rw [hzero,hq,hs,hk]

theorem ff_o6_quadrature_exterior_unit_no_uniform_bound (p : N) (g : FFLateralSite)
    (w : TreeN → F) (m : TreeN) :
    ∃ x : H p, E p x = 𝟙 ∧ ffO6Quadrature p g w m x = omegaHaarCompletion_zero p ∧
        ffO6SkewQuadrature p g w m x = omegaHaarCompletion_zero p ∧
        ffO6SymmetricEnergy p g w m x = omegaHaarCompletion_zero p := by
    let x := X p g (s m)
    have hu : W p g w false m x = omegaHaarCompletion_zero p :=
        ff_o6_window_outside p g w false m (s m) (TreeN.le_of_lt (TreeN.lt_succ_self m))
    have hd : W p g w true m x = omegaHaarCompletion_zero p :=
        ff_o6_window_outside p g w true m m (TreeN.le_refl m)
    refine ⟨x,?_,?_,?_,?_⟩
    · rw [← omegaHaarCompletion_pair_self]
      exact ff_o6_lateral_unit p g (s m)
    · rw [ffO6Quadrature,hu,hd,omegaHaarCompletion_add_zero]
    · rw [ffO6SkewQuadrature,hu,hd]
      exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    · rw [ffO6SymmetricEnergy,hu,hd,ff_o6_window_zero,ff_o6_window_zero,omegaHaarCompletion_add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_quadrature_symmetric
#print axioms LocalStar.Rootless.ff_o6_skew_quadrature_skew
#print axioms LocalStar.Rootless.ff_o6_skew_quadrature_zero_mean
#print axioms LocalStar.Rootless.ff_o6_quadrature_pair_exact
#print axioms LocalStar.Rootless.ff_o6_quadrature_uncertainty

#print axioms LocalStar.Rootless.ff_o6_symmetric_energy_expectation
#print axioms LocalStar.Rootless.ff_o6_taper_vacuum_energies

#print axioms LocalStar.Rootless.ff_o6_taper_vacuum_exact_energy_and_sharp
#print axioms LocalStar.Rootless.ff_o6_quadrature_exterior_unit_no_uniform_bound
