import Phase3_0176.GenesisPhaseStationarity
import Phase3_0175.GenesisExteriorOutlet
import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "half" => TreeR.ofQ omegaHalfQ

private theorem delay_half_double (x : R) : half * (x+x) = x := by
  rw [← omegaRealTwo_mul_eq_add,omegaRealHalf_two_mul]

private theorem delay_half_energy (x y : R) :
    (half*half)*((x+x)+(y+y)) = half*(x+y) := by
  rw [← omegaRealTwo_mul_eq_add x,← omegaRealTwo_mul_eq_add y,← left_distrib,
      mul_assoc,omegaRealHalf_two_mul]

def ffDRPDelayHalfPair (p : N) (x y : H p) : H p × H p :=
  (S p half (A p x y),S p half (D p x y))

theorem ff_drp_delay_half_pair_sum (p : N) (x y : H p) :
    A p (ffDRPDelayHalfPair p x y).1 (ffDRPDelayHalfPair p x y).2 = x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (A p (S p half (A p x y)) (S p half (D p x y))) = B p z x
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_right,← left_distrib,add_add_add_comm,
      add_neg_cancel,add_zero,delay_half_double]

theorem ff_drp_delay_half_pair_difference (p : N) (x y : H p) :
    D p (ffDRPDelayHalfPair p x y).1 (ffDRPDelayHalfPair p x y).2 = y := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (D p (S p half (A p x y)) (S p half (D p x y))) = B p z y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_right,← mul_neg,← left_distrib,neg_add,neg_neg,
      add_add_add_comm,add_neg_cancel,zero_add,delay_half_double]

theorem ff_drp_delay_half_pair_reconstruct (p : N) (x y : H p) :
    ffDRPDelayHalfPair p (A p x y) (D p x y) = (x,y) := by
  apply Prod.ext
  · apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (S p half (A p (A p x y) (D p x y))) = B p z x
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_add_add_comm,add_neg_cancel,add_zero,delay_half_double]
  · apply omegaHaarCompletion_pair_ext p
    intro z
    change B p z (S p half (D p (A p x y) (D p x y))) = B p z y
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,delay_half_double]

theorem ff_drp_delay_half_pair_energy (p : N) (x y : H p) :
    E p (ffDRPDelayHalfPair p x y).2 + E p (ffDRPDelayHalfPair p x y).1 =
      half*(E p x+E p y) := by
  change E p (S p half (D p x y)) + E p (S p half (A p x y)) = _
  rw [omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,← left_distrib,
      omegaHaarCompletion_parallelogram]
  exact delay_half_energy _ _

def ffDRPDelayDilation (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) : H p × H p :=
  ffDRPDelayHalfPair p (A p x y) (L p g r (D p x y))

theorem ff_drp_delay_dilation_energy (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) :
    E p (ffDRPDelayDilation p g r x y).2 + E p (ffDRPDelayDilation p g r x y).1 = E p x+E p y := by
  unfold ffDRPDelayDilation
  rw [ff_drp_delay_half_pair_energy,ff_lateral_limit_energy,
      add_comm (E p (A p x y)) (E p (D p x y)),omegaHaarCompletion_parallelogram,
      ← omegaRealTwo_mul_eq_add (E p x),← omegaRealTwo_mul_eq_add (E p y),
      ← left_distrib,omegaRealHalf_two_mul]

theorem ff_drp_delay_dilation_inverse (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) :
    ffDRPDelayDilation p g (!r) (ffDRPDelayDilation p g r x y).1
      (ffDRPDelayDilation p g r x y).2 = (x,y) := by
  unfold ffDRPDelayDilation
  rw [ff_drp_delay_half_pair_sum,ff_drp_delay_half_pair_difference,ff_lateral_limit_inverse,
      ff_drp_delay_half_pair_reconstruct]

private theorem delay_half_eps : omegaHalfQ = eps (K := QStar) TreeN.one := by
  exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem ff_drp_delay_dilation_vacuum (p : N) (g : FFLateralSite) (x : H p) :
    let v := omegaHaarCompletion_reminimize p (ffPhaseOutput g) x
    let z := ffDRPDelayDilation p g false v (Z p)
    E p z.1 = ffPersistentPhaseEffect p g false x ∧ E p z.2 = ffPersistentPhaseEffect p g true x := by
  dsimp only
  unfold ffDRPDelayDilation ffDRPDelayHalfPair ffPersistentPhaseEffect
  rw [omegaHaarCompletion_add_zero,p3gp_difference_zero_right,delay_half_eps]
  exact ⟨rfl,rfl⟩

def ffDRPDelayCell (p : N) (d m x : H p) : H p :=
  ffOutletRankReflection p half (D p d m) x

private theorem delay_half_two : half*(𝟙+𝟙) = 𝟙 := delay_half_double 𝟙

theorem ff_drp_delay_cell_pair (p : N) (d m x y : H p)
    (hd : B p d d = 𝟙+𝟙) (hm : B p m m = 𝟙+𝟙) (hmd : B p m d = 𝟘) :
    B p (ffDRPDelayCell p d m x) (ffDRPDelayCell p d m y) = B p x y := by
  unfold ffDRPDelayCell
  apply ff_outlet_rank_pair
  apply ff_outlet_matched_reflection
  · rw [hd,delay_half_two]
  · exact hm.trans hd.symm
  · exact hmd

theorem ff_drp_delay_cell_action (p : N) (s d m : H p) (a b c : R)
    (hd : B p d d = 𝟙+𝟙) (hm : B p m m = 𝟙+𝟙) (hmd : B p m d = 𝟘)
    (hds : B p d s = 𝟘) (hms : B p m s = 𝟘) :
    ffDRPDelayCell p d m (A p (S p a s) (A p (S p b d) (S p c m))) =
      A p (S p a s) (A p (S p b m) (S p c d)) := by
  have hn : half * B p (D p d m) (D p d m) = 𝟙+𝟙 := by
    apply ff_outlet_matched_reflection
    · rw [hd,delay_half_two]
    · exact hm.trans hd.symm
    · exact hmd
  have hleft : ffOutletRankReflection p half (D p d m) d = m := by
    apply ff_outlet_matched_swap
    · rw [hd,delay_half_two]
    · exact hmd
  have hright : ffOutletRankReflection p half (D p d m) m = d := by
    have hh := ff_outlet_rank_involutive p half (D p d m) d hn
    rw [hleft] at hh
    exact hh
  have hfix : ffOutletRankReflection p half (D p d m) s = s := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left,hds,hms,neg_zero,add_zero]
  unfold ffDRPDelayCell
  rw [ff_outlet_rank_add,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
      ff_outlet_rank_scale,hfix,hleft,hright]

theorem ff_drp_delay_cell_coherent_records (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (a d : R) (ha : 𝟘 < a) (hd : 𝟘 < d) :
    let w := ffDRPProtectedRound p g f (ffDRPBank p g TreeN.zero [a+d,a + -d])
    𝟘 < E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false) w) ∧
    𝟘 < E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g true) w) := by
  dsimp only
  rw [ff_drp_protected_first_write p g h f]
  obtain ⟨h₁,h₂⟩ := ff_drp_protected_fixed_energy p g a d (TreeN.succ (TreeN.succ TreeN.zero))
  rw [h₁,h₂]
  have ht : (𝟘 : R) < 𝟙+𝟙 := by
    have hh := TreeR.add_lt_add_right (𝟙 : R) (TreeR.zero_lt_one (K := QStar))
    rw [zero_add] at hh
    exact TreeR.lt_trans (TreeR.zero_lt_one (K := QStar)) hh
  exact ⟨TreeR.mul_pos (TreeR.mul_pos ha ha) ht,TreeR.mul_pos (TreeR.mul_pos hd hd) ht⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffDRPDelayHalfPair
#print axioms LocalStar.Rootless.ff_drp_delay_half_pair_sum
#print axioms LocalStar.Rootless.ff_drp_delay_half_pair_difference
#print axioms LocalStar.Rootless.ff_drp_delay_half_pair_reconstruct
#print axioms LocalStar.Rootless.ff_drp_delay_half_pair_energy
#print axioms LocalStar.Rootless.ffDRPDelayDilation
#print axioms LocalStar.Rootless.ff_drp_delay_dilation_energy
#print axioms LocalStar.Rootless.ff_drp_delay_dilation_inverse
#print axioms LocalStar.Rootless.ff_drp_delay_dilation_vacuum
#print axioms LocalStar.Rootless.ffDRPDelayCell
#print axioms LocalStar.Rootless.ff_drp_delay_cell_pair
#print axioms LocalStar.Rootless.ff_drp_delay_cell_action
#print axioms LocalStar.Rootless.ff_drp_delay_cell_coherent_records
