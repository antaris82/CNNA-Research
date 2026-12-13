import Phase3_0204.FoilO6BilateralEnergyObstruction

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
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffO6WeightedWindow

def ffO6SwapArms (g : FFLateralSite) : FFLateralSite :=
    {g with out := g.inlet, inlet := g.out, separate := Ne.symm g.separate}

theorem ff_o6_swap_arms_involutive (g : FFLateralSite) :
    ffO6SwapArms (ffO6SwapArms g) = g := by
    cases g
    rfl

theorem ff_o6_swap_arms_modes (p : N) (g : FFLateralSite) (j : TreeN) :
    X p (ffO6SwapArms g) j = Y p g j ∧ Y p (ffO6SwapArms g) j = X p g j :=
    ⟨rfl,rfl⟩

def ffO6MirroredEnergy (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x : V p) : V p :=
    A p (ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m x)
        (ffO6SymmetricEnergy p (ffO6SwapArms g) (ffO6TaperWeight r m) m x)

theorem ff_o6_mirrored_energy_arm_exchange (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x : V p) :
    ffO6MirroredEnergy p (ffO6SwapArms g) r m x = ffO6MirroredEnergy p g r m x := by
    unfold ffO6MirroredEnergy
    rw [ff_o6_swap_arms_involutive]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,add_comm]

private theorem ff_o6_part_dark (p : N) (g : FFLateralSite) (w : TreeN → F) (m j : TreeN) :
    ffO6SymmetricEnergy p g w m (Y p g j) = Z p := by
    rw [ffO6SymmetricEnergy,ff_o6_weighted_window_annihilates_inlet,ff_o6_weighted_window_annihilates_inlet,
        ff_o6_window_zero,ff_o6_window_zero,omegaHaarCompletion_add_zero]

theorem ff_o6_mirrored_energy_nonnegative (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x : V p) :
    𝟘 ≤ B p x (ffO6MirroredEnergy p g r m x) := by
    rw [ffO6MirroredEnergy,omegaHaarCompletion_pair_add_right,
        ff_o6_symmetric_energy_expectation,ff_o6_symmetric_energy_expectation]
    apply (TreeR.nonneg_iff _).2
    exact TreeR.rnonneg_add
        (TreeR.rnonneg_add
            ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _))
            ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _)))
        (TreeR.rnonneg_add
            ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _))
            ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _)))

theorem ff_o6_mirrored_energy_selfadjoint (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x y : V p) :
    B p (ffO6MirroredEnergy p g r m x) y = B p x (ffO6MirroredEnergy p g r m y) := by
    let w := ffO6TaperWeight r m
    have hs (g' : FFLateralSite) :
        B p (ffO6SymmetricEnergy p g' w m x) y = B p x (ffO6SymmetricEnergy p g' w m y) := by
        let up := W p g' w false m
        let dn := W p g' w true m
        have hu (a b : V p) : B p (up a) b = B p a (dn b) := ff_o6_weighted_window_adjoint p g' w m a b
        have hd (a b : V p) : B p (dn a) b = B p a (up b) := by
            rw [omegaHaarCompletion_pair_comm p (dn a) b,← hu b a,omegaHaarCompletion_pair_comm p (up b) a]
        change B p (A p (dn (up x)) (up (dn x))) y = B p x (A p (dn (up y)) (up (dn y)))
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            hd (up x) y,hu (dn x) y,hu x (up y),hd x (dn y)]
    unfold ffO6MirroredEnergy
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,hs g,hs (ffO6SwapArms g)]

theorem ff_o6_mirrored_energy_levels (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLE j m) :
    ffO6MirroredEnergy p g r m (X p g j) = S p (ffO6TaperLevel r m j) (X p g j) ∧
        ffO6MirroredEnergy p g r m (Y p g j) = S p (ffO6TaperLevel r m j) (Y p g j) := by
    constructor
    · have h : ffO6SymmetricEnergy p (ffO6SwapArms g) (ffO6TaperWeight r m) m (X p g j) = Z p := by
          rw [← (ff_o6_swap_arms_modes p g j).2,ff_o6_part_dark]
      rw [ffO6MirroredEnergy,h,omegaHaarCompletion_add_zero,ff_o6_taper_energy_level p g r hr m j hj]
    · have h := ff_o6_taper_energy_level p (ffO6SwapArms g) r hr m j hj
      rw [(ff_o6_swap_arms_modes p g j).1] at h
      rw [ffO6MirroredEnergy,ff_o6_part_dark,omegaHaarCompletion_zero_add,h]

private theorem ff_o6_transport_diag_step (p : N) (g : FFLateralSite) (K : V p → V p)
    (x y : V p) (a b : F) (hT : L p g false x = y)
    (ha : K x = S p a x) (hb : K y = S p b y) :
    D p (K (L p g false x)) (L p g false (K x)) = S p (b+ -a) y := by
    rw [hT,hb,ha,ff_lateral_limit_scale,hT]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem ff_o6_mirrored_energy_seam (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) :
    let k := ffO6MirroredEnergy p g r m
    k (Y p g o) = S p r (Y p g o) ∧ k (X p g o) = S p r (X p g o) ∧
        D p (k (L p g false (Y p g o))) (L p g false (k (Y p g o))) = Z p := by
    dsimp only
    have hh := ff_o6_mirrored_energy_levels p g r hr m o (TreeN.zero_le m)
    change ffO6MirroredEnergy p g r m (X p g o) = S p (ffO6TaperGain r m o) (X p g o) ∧
        ffO6MirroredEnergy p g r m (Y p g o) = S p (ffO6TaperGain r m o) (Y p g o) at hh
    rw [ff_o6_taper_gain_first r m hm] at hh
    refine ⟨hh.2,hh.1,?_⟩
    rw [ff_o6_transport_diag_step p g _ _ _ r r (ff_lateral_limit_arrows p g o).1 hh.2 hh.1,
        add_neg_cancel,omegaHaarCompletion_scale_zero]

theorem ff_o6_mirrored_energy_opposite_gaps (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLT j m) :
    let k := ffO6MirroredEnergy p g r m
    let x := X p g j
    let y := Y p g (s j)
    D p (k (L p g false x)) (L p g false (k x)) = S p (ffO6TaperGap r m j) (X p g (s j)) ∧
        D p (k (L p g false y)) (L p g false (k y)) = S p (-ffO6TaperGap r m j) (Y p g j) := by
    dsimp only
    have ha := ff_o6_mirrored_energy_levels p g r hr m j (TreeN.le_of_lt hj)
    have hb := ff_o6_mirrored_energy_levels p g r hr m (s j) (TreeN.succ_le_of_lt hj)
    have ht := ff_lateral_limit_arrows p g j
    refine ⟨ff_o6_transport_diag_step p g _ _ _ _ _ ht.2.1 ha.1 hb.1,?_⟩
    rw [ff_o6_transport_diag_step p g _ _ _ _ _ ht.2.2.1 hb.2 ha.2,
        ffO6TaperGap,neg_add,neg_neg,add_comm (-(ffO6TaperLevel r m (s j)))]

theorem ff_o6_mirrored_energy_two_edge_forecast_split (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) :
    let m := s (s o)
    let k := ffO6MirroredEnergy p g r m
    let x := X p g o
    let y := Y p g o
    k x = S p r x ∧ k y = S p r y ∧
        B p (L p g false x) (k (L p g false x)) = r+r ∧
        B p (L p g false y) (k (L p g false y)) = r := by
    dsimp only
    let m := s (s o)
    let k := ffO6MirroredEnergy p g r m
    have hm : TreeN.PathLT o m := TreeN.zero_lt_succ _
    have hs := ff_o6_mirrored_energy_seam p g r hr m hm
    have h1 := (ff_o6_mirrored_energy_levels p g r hr m (s o)
        (TreeN.le_of_lt (TreeN.lt_succ_self (s o)))).1
    change k (X p g (s o)) = S p (ffO6TaperGain r m (s o)+ffO6TaperGain r m o) (X p g (s o)) at h1
    rw [ff_o6_taper_gain_last r (s o),
        ff_o6_taper_gain_first r m hm] at h1
    refine ⟨hs.2.1,hs.1,?_,?_⟩
    · rw [(ff_lateral_limit_arrows p g o).2.1]
      change B p (X p g (s o)) (k (X p g (s o))) = r+r
      rw [h1,omegaHaarCompletion_pair_scale_right,
          ff_lateral_out_unit,mul_one]
    · rw [(ff_lateral_limit_arrows p g o).1,hs.2.1,omegaHaarCompletion_pair_scale_right,
          ff_lateral_out_unit,mul_one]

theorem ff_o6_mirrored_energy_finite_forecast_split (p : N) (g : FFLateralSite) (r : F)
    (hr : 𝟘 ≤ r) (l : TreeN) (hl : TreeN.PathLT o l) :
    let k := ffO6MirroredEnergy p g r (s (s o))
    let u := r181ResponseEval p (ffWindowDirection p g false l)
    let x := X p g o
    let y := Y p g o
    k x = S p r x ∧ k y = S p r y ∧
        B p (u x) (k (u x)) = r+r ∧ B p (u y) (k (u y)) = r := by
    dsimp only
    have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
    have hX : r181ResponseEval p (ffWindowDirection p g false l) (X p g o) = X p g (s o) :=
        ff_buffer_outgoing p g.node g.arity g.out g.inlet hh l o hl
    have hY : r181ResponseEval p (ffWindowDirection p g false l) (Y p g o) = X p g o :=
        ff_buffer_admit p g.node g.arity g.out g.inlet hh l
    rw [hX,hY]
    have hn := ff_o6_mirrored_energy_two_edge_forecast_split p g r hr
    dsimp only at hn
    rw [(ff_lateral_limit_arrows p g o).1,(ff_lateral_limit_arrows p g o).2.1] at hn
    exact hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_swap_arms_modes
#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_nonnegative
#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_levels
#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_seam
#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_opposite_gaps
#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_two_edge_forecast_split

#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_selfadjoint

#print axioms LocalStar.Rootless.ff_o6_swap_arms_involutive
#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_arm_exchange

#print axioms LocalStar.Rootless.ff_o6_mirrored_energy_finite_forecast_split
