import Phase3_0265.FixedRadiativeRecord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.FixedRecord

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "Y" => ffLateralOut p c.g.second
local notation "M" => L (s (s (s o)))
local notation "O" => Radiative.orbit p c b
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
local notation "ep" => (fun k : TreeN => ofQ (eps (K := QStar) k))
set_option maxHeartbeats 320000


theorem output_tail_mode (j : TreeN) :
    P p (ffTailArm c.g.second.node c.g.second.arity c.g.second.out j) (Y j) = Y j :=
    ff_window_front_contains p c.g.second.node c.g.second.arity c.g.second.out j j (TreeN.le_refl _)

theorem moving_band_outside_fixed_region (j : TreeN) : P p (region c) (Y j) = Z p := by
    have hd : R251EdgeDisjoint (region c) (ffTailArm c.g.second.node c.g.second.arity c.g.second.out j) :=
        ff_tail_arms_disjoint c.g.first.node c.g.first.arity c.g.second.arity c.l c.g.second.out c.so _ j
    rw [← output_tail_mode p c j]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd

theorem all_fixed_probe_tail (z : V p) (k : TreeN) :
    ∃ m : TreeN, ∀ j, TreeN.PathLE m j → B p z (Y j) * B p z (Y j) ≤ ep k := by
    obtain ⟨m,hm⟩ := ff_tail_uniform_sector p z k
    refine ⟨m,fun j hj => ?_⟩
    let t := ffTailArm c.g.second.node c.g.second.arity c.g.second.out j
    have ht : TreeN.PathLT m (ffSideDepth t.root) := by
        unfold t FFLateralSite.node
        rw [ff_tail_arm_depth]
        exact TreeN.lt_of_le_of_lt hj (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) (TreeN.le_add _ _))
    have he := hm t ht
    have h := r61C_haarPair_cauchySchwarz p (Y j) (P p t z)
    have hh : B p (Y j) (P p t z) = B p (Y j) z := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,output_tail_mode]
    rw [hh,output_unit,one_mul,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_comm p (Y j) z] at h
    exact TreeR.le_trans h he

theorem common_write_preserve_impossible (U : V p → V p)
    (hp : ∀ x y, B p (U x) (U y) = B p x y)
    (hw : U (Y (s o)) = M) (hr : U M = M) : False := by
    have h := hp (Y (s o)) M
    rw [hw,hr,LoadedContact.same,mode_out_orth] at h
    have h' : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    rw [h] at h'
    exact TreeR.lt_irrefl _ h'

theorem common_writes_displace_previous (U : V p → V p)
    (hp : ∀ x y, B p (U x) (U y) = B p x y)
    (hw : U (Y (s o)) = M) : B p M (U M) = 𝟘 := by
    have h := hp (Y (s o)) M
    rwa [hw,mode_out_orth] at h

theorem capture_on_stored (x : V p) (j : TreeN) :
    I (O (capture p c x) j) = 𝟘 →
        B p M (capture p c (O (capture p c x) j)) = 𝟘 ∧
        B p M (O (capture p c x) j) = I x := by
    intro h
    constructor
    · rw [capture_read,h]
    · rw [fixed_orbit,capture_read]

theorem retained_margin (x : V p) (t : F) (ht : t < I x * I x) (j : TreeN) :
    t < E p (P p (region c) (O (capture p c x) j)) :=
    TreeR.lt_of_lt_of_le ht (fixed_region_energy_lower p c b x j)

theorem prefix_margin (x y : V p) (h n j : TreeN) (he : Radiative.equalPrefix p c x y h)
    (hn : TreeN.PathLT n h) (t : F) (ht : t < I (O x (s n))*I (O x (s n))) :
    t < E p (P p (region c) (O (capture p c (O y (s n))) j)) := by
    apply retained_margin p c b
    rw [← Radiative.prefix_fresh_read p c b x y h n he hn]
    exact ht

end CNNA.Radiative.FixedRecord
