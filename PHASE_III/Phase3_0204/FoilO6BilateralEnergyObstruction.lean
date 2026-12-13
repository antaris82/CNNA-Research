import Phase3_0204.FoilO6EnergyGaps
import Phase3_0174.GenesisLocalComplexCut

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
local notation "C" => ffO6LadderCount
local notation "W" => ffO6WeightedWindow
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy

def ffO6UniformTransportStep (p : N) (g : FFLateralSite) (K : V p → V p) (d : F) (x : V p) : Prop :=
    K (L p g false x) = A p (L p g false (K x)) (S p d (L p g false x))

theorem ff_o6_uniform_transport_backstep (p : N) (g : FFLateralSite) (K : V p → V p)
    (r d : F) (x : V p) (hx : ffO6UniformTransportStep p g K d x)
    (hr : K (L p g false x) = S p r (L p g false x)) :
    K x = S p (r+ -d) x := by
    unfold ffO6UniformTransportStep at hx
    have hh : L p g false (K x) = L p g false (S p (r+ -d) x) := by
        rw [ff_lateral_limit_scale]
        apply omegaHaarCompletion_pair_ext p
        intro z
        have h := congrArg (B p z) (hx.symm.trans hr)
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right] at h
        rw [omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul,← h,add_assoc,add_neg_cancel,add_zero]
    have h := congrArg (L p g true) hh
    change L p g true (L p g false (K x)) = L p g true (L p g false (S p (r+ -d) x)) at h
    exact (ff_lateral_limit_inverse p g false (K x)).symm.trans
        (h.trans (ff_lateral_limit_inverse p g false (S p (r+ -d) x)))

private theorem ff_o6_count_zero : C o = 𝟘 := ofQ_zero

private theorem ff_o6_count_succ (n : TreeN) : C (s n) = 𝟙+C n := by
    change ofQ ((𝟙 : QStar)+natCast n) = _
    rw [ofQ_add,ofQ_one]
    rfl

theorem ff_o6_uniform_transport_inlet_levels (p : N) (g : FFLateralSite) (K : V p → V p) (r d : F)
    (h : ∀ j, ffO6UniformTransportStep p g K d (Y p g j))
    (hr : K (X p g o) = S p r (X p g o)) (j : TreeN) :
    K (Y p g j) = S p (r+ -(C (s j)*d)) (Y p g j) := by
    induction j with
    | nil =>
        change K (Y p g o) = S p (r+ -(C (s o)*d)) (Y p g o)
        rw [ff_o6_count_succ,ff_o6_count_zero,add_zero,one_mul]
        apply ff_o6_uniform_transport_backstep p g K r d (Y p g o) (h o)
        rw [(ff_lateral_limit_arrows p g o).1]
        exact hr
    | cons hchild j ih =>
        cases hchild
        change K (Y p g (s j)) = S p (r+ -(C (s (s j))*d)) (Y p g (s j))
        have hh : K (L p g false (Y p g (s j))) =
            S p (r+ -(C (s j)*d)) (L p g false (Y p g (s j))) := by
            rw [(ff_lateral_limit_arrows p g j).2.2.1]
            exact ih
        have ht := ff_o6_uniform_transport_backstep p g K (r+ -(C (s j)*d)) d (Y p g (s j)) (h (s j)) hh
        rw [ht,ff_o6_count_succ (s j),right_distrib,one_mul,neg_add,add_comm (-d),← add_assoc]

theorem ff_o6_uniform_transport_inlet_read (p : N) (g : FFLateralSite) (K : V p → V p) (r d : F)
    (h : ∀ j, ffO6UniformTransportStep p g K d (Y p g j))
    (hr : K (X p g o) = S p r (X p g o)) (j : TreeN) :
    B p (Y p g j) (K (Y p g j)) = r+ -(C (s j)*d) := by
    rw [ff_o6_uniform_transport_inlet_levels p g K r d h hr j,omegaHaarCompletion_pair_scale_right,
        ff_lateral_in_unit,mul_one]

private theorem ff_o6_signed_levels_unbounded (r d b : F) (hd : 𝟘 < d) :
    ∃ n : TreeN, r+ -(C (s n)*d) < b := by
    obtain ⟨di,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hd : RApart d 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (di*(r+ -b))
    have hc : C n < C (s n) := TreeR.ofQ_lt_ofQ (TOField.natCast_lt (TreeN.lt_succ_self n))
    have hx : di*(r+ -b) < C (s n) := TreeR.lt_of_lt_of_le hn (TreeR.le_of_lt hc)
    have hm := TreeR.mul_lt_mul_of_pos_left hd hx
    rw [← mul_assoc,hi,one_mul,mul_comm d (C (s n))] at hm
    have h1 := TreeR.add_lt_add_right b hm
    rw [add_assoc,neg_add_cancel,add_zero] at h1
    have h2 := TreeR.add_lt_add_right (-(C (s n)*d)) h1
    rw [add_assoc,add_comm b (-(C (s n)*d)),← add_assoc,add_neg_cancel,zero_add] at h2
    exact ⟨n,h2⟩

theorem ff_o6_uniform_transport_unbounded_below (p : N) (g : FFLateralSite) (K : V p → V p) (r d : F)
    (hd : 𝟘 < d) (h : ∀ j, ffO6UniformTransportStep p g K d (Y p g j))
    (hr : K (X p g o) = S p r (X p g o)) (b : F) :
    ∃ x : V p, omegaHaarCompletion_energy p x = 𝟙 ∧ B p x (K x) < b := by
    obtain ⟨n,hn⟩ := ff_o6_signed_levels_unbounded r d b hd
    refine ⟨Y p g n,?_,?_⟩
    · rw [← omegaHaarCompletion_pair_self,ff_lateral_in_unit]
    · rw [ff_o6_uniform_transport_inlet_read p g K r d h hr n]
      exact hn

theorem ff_o6_harmonic_transport_negative_first_inlet (p : N) (g : FFLateralSite) (K : V p → V p) (r : F)
    (h : ffO6UniformTransportStep p g K (r+r) (Y p g o))
    (hr : K (X p g o) = S p r (X p g o)) :
    B p (Y p g o) (K (Y p g o)) = -r := by
    have hh : K (L p g false (Y p g o)) = S p r (L p g false (Y p g o)) := by
        rw [(ff_lateral_limit_arrows p g o).1]
        exact hr
    rw [ff_o6_uniform_transport_backstep p g K r (r+r) (Y p g o) h hh,
        omegaHaarCompletion_pair_scale_right,ff_lateral_in_unit,mul_one,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem ff_o6_unweighted_transport_gap (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLT j m) :
    let k := ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m
    let x := X p g j
    D p (k (L p g false x)) (L p g false (k x)) = S p (ffO6TaperGap r m j) (L p g false x) := by
    dsimp only
    rw [(ff_lateral_limit_arrows p g j).2.1,ff_o6_taper_energy_level p g r hr m (s j) (TreeN.succ_le_of_lt hj),
        ff_o6_taper_energy_level p g r hr m j (TreeN.le_of_lt hj),ff_lateral_limit_scale,
        (ff_lateral_limit_arrows p g j).2.1]
    unfold ffO6TaperGap
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem ff_o6_weighted_window_annihilates_inlet (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (m j : TreeN) : W p g w v m (Y p g j) = Z p := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        change A p (W p g w v m (Y p g j)) (ffO6WindowEdge p g w v m (Y p g j)) = _
        rw [ih,omegaHaarCompletion_zero_add]
        have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
        have hpair (k : TreeN) : B p (X p g k) (Y p g j) = 𝟘 :=
            ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet hh k j
        cases v
        · change S p (w m*B p (X p g m) (Y p g j)) (X p g (s m)) = _
          rw [hpair,mul_zero,omegaHaarCompletion_scale_zero]
        · change S p (w m*B p (X p g (s m)) (Y p g j)) (X p g m) = _
          rw [hpair,mul_zero,omegaHaarCompletion_scale_zero]

theorem ff_o6_actual_entrance_transport_gap (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) :
    let k := ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m
    let x := Y p g o
    let comm := D p (k (L p g false x)) (L p g false (k x))
    comm = S p r (X p g o) ∧ E p (D p comm (S p (r+r) (X p g o))) = r*r := by
    dsimp only
    let w := ffO6TaperWeight r m
    let k := ffO6SymmetricEnergy p g w m
    have hz : k (Y p g o) = Z p := by
        unfold k ffO6SymmetricEnergy
        rw [ff_o6_weighted_window_annihilates_inlet,ff_o6_weighted_window_annihilates_inlet,
            ff_o6_window_zero,ff_o6_window_zero,omegaHaarCompletion_add_zero]
    have hR : L p g false (Z p) = Z p := by
        rw [← omegaHaarCompletion_scale_zero p (Y p g o),ff_lateral_limit_scale,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]
    have hcomm : D p (k (L p g false (Y p g o))) (L p g false (k (Y p g o))) = S p r (X p g o) := by
        rw [(ff_lateral_limit_arrows p g o).1,hz,hR]
        change D p (ffO6SymmetricEnergy p g w m (X p g o)) (Z p) = _
        rw [ff_o6_taper_energy_level p g r hr m o (TreeN.zero_le m)]
        change D p (S p (ffO6TaperGain r m o) (X p g o)) (Z p) = _
        rw [ff_o6_taper_gain_first r m hm]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    have hd : D p (S p r (X p g o)) (S p (r+r) (X p g o)) = S p (-r) (X p g o) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            right_distrib,neg_add,← add_assoc,add_neg_cancel,zero_add,neg_mul]
    have he : E p (X p g o) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self,ff_lateral_out_unit]
    change D p (k (L p g false (Y p g o))) (L p g false (k (Y p g o))) = S p r (X p g o) ∧
        E p (D p (D p (k (L p g false (Y p g o))) (L p g false (k (Y p g o))))
            (S p (r+r) (X p g o))) = r*r
    refine ⟨hcomm,?_⟩
    rw [hcomm,hd,omegaHaarCompletion_energy_scale,he,mul_one,neg_mul_neg]

theorem ff_o6_uniform_transport_expectation_step (p : N) (g : FFLateralSite) (K : V p → V p)
    (d : F) (x : V p) (h : ffO6UniformTransportStep p g K d x) :
    B p (L p g false x) (K (L p g false x)) = B p x (K x) + d*E p x := by
    unfold ffO6UniformTransportStep at h
    rw [h,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_lateral_limit_pair,ff_lateral_limit_pair,omegaHaarCompletion_pair_self]

theorem ff_o6_inlet_drift_no_lower_bound (p : N) (g : FFLateralSite) (K : V p → V p)
    (d : F) (hd : 𝟘 < d)
    (h : ∀ j, B p (Y p g j) (K (Y p g j)) + d ≤
        B p (L p g false (Y p g j)) (K (L p g false (Y p g j)))) (b : F) :
    ∃ x : V p, E p x = 𝟙 ∧ B p x (K x) < b := by
    let r := B p (X p g o) (K (X p g o))
    let q (j : TreeN) := B p (Y p g j) (K (Y p g j))
    have hlevels (n : TreeN) : q n ≤ r+ -(C (s n)*d) := by
        induction n with
        | nil =>
            change q o ≤ r+ -(C (s o)*d)
            have hh := h o
            rw [(ff_lateral_limit_arrows p g o).1] at hh
            change q o+d ≤ r at hh
            have hh' := TreeR.add_le_add_right (-d) hh
            rw [add_assoc,add_neg_cancel,add_zero] at hh'
            rw [ff_o6_count_succ,ff_o6_count_zero,add_zero,one_mul]
            exact hh'
        | cons hchild n ih =>
            cases hchild
            change q (s n) ≤ r+ -(C (s (s n))*d)
            have hh := h (s n)
            rw [(ff_lateral_limit_arrows p g n).2.2.1] at hh
            change q (s n)+d ≤ q n at hh
            have hh' := TreeR.add_le_add_right (-d) (TreeR.le_trans hh ih)
            rw [add_assoc (q (s n)),add_neg_cancel,add_zero] at hh'
            rw [ff_o6_count_succ (s n),right_distrib,one_mul,neg_add,add_comm (-d),← add_assoc]
            exact hh'
    obtain ⟨n,hn⟩ := ff_o6_signed_levels_unbounded r d b hd
    refine ⟨Y p g n,?_,TreeR.lt_of_le_of_lt (hlevels n) hn⟩
    rw [← omegaHaarCompletion_pair_self,ff_lateral_in_unit]

theorem ff_o6_uniform_transport_no_lower_bound (p : N) (g : FFLateralSite) (K : V p → V p)
    (d : F) (hd : 𝟘 < d) (h : ∀ j, ffO6UniformTransportStep p g K d (Y p g j))
    (b : F) : ∃ x : V p, E p x = 𝟙 ∧ B p x (K x) < b := by
    apply ff_o6_inlet_drift_no_lower_bound p g K d hd _ b
    intro j
    have hh := ff_o6_uniform_transport_expectation_step p g K d (Y p g j) (h j)
    have he : E p (Y p g j) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self,ff_lateral_in_unit]
    rw [he,mul_one] at hh
    rw [hh]
    exact TreeR.le_refl _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_uniform_transport_backstep
#print axioms LocalStar.Rootless.ff_o6_uniform_transport_inlet_levels
#print axioms LocalStar.Rootless.ff_o6_uniform_transport_inlet_read
#print axioms LocalStar.Rootless.ff_o6_uniform_transport_unbounded_below
#print axioms LocalStar.Rootless.ff_o6_harmonic_transport_negative_first_inlet
#print axioms LocalStar.Rootless.ff_o6_unweighted_transport_gap

#print axioms LocalStar.Rootless.ff_o6_weighted_window_annihilates_inlet
#print axioms LocalStar.Rootless.ff_o6_actual_entrance_transport_gap

#print axioms LocalStar.Rootless.ff_o6_uniform_transport_expectation_step
#print axioms LocalStar.Rootless.ff_o6_uniform_transport_no_lower_bound

#print axioms LocalStar.Rootless.ff_o6_inlet_drift_no_lower_bound
