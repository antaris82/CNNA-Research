import ArmVacuumDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => ffO6LadderCount
local notation "R" => ffO6WindowReciprocal
local notation "L" => ffO6TaperLevel
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ffLateralLimit
local notation "P" => omegaHaarCompletion_reminimize

theorem ff_o6_age_reciprocal_double (m : TreeN) (hm : TreeN.PathLT o m) :
    R (m+m)+R (m+m) = R m := by
    have hc : C (m+m) = C m+C m := by
        unfold ffO6LadderCount
        rw [natCast_add,ofQ_add]
    have h := ff_o6_window_reciprocal_count (m+m) (TreeN.lt_of_lt_of_le hm (TreeN.le_add m m))
    rw [hc,left_distrib,← right_distrib] at h
    calc
        _ = (R (m+m)+R (m+m))*(C m*R m) := by
            rw [mul_comm (C m),ff_o6_window_reciprocal_count m hm,mul_one]
        _ = _ := by rw [← mul_assoc,h,one_mul]

theorem ff_o6_age_cancel_error (r : F) (m j : TreeN) (hm : TreeN.PathLT o m) :
    L r (m+m) j + L r (m+m) j + -L r m j = ffO6ArmLevel r j := by
    have h2 := TreeN.lt_of_lt_of_le hm (TreeN.le_add m m)
    rw [ff_o6_vac_fixed_mode_error r (m+m) j h2,ff_o6_vac_fixed_mode_error r m j hm,
        ← ff_o6_age_reciprocal_double m hm,left_distrib ((r+r)*C j*C j)]
    generalize ffO6ArmLevel r j = a
    generalize (r+r)*C j*C j*R (m+m) = b
    rw [add_add_add_comm a (-b) a (-b),← neg_add,add_assoc a a (-(b+b)),
        add_assoc a (a+ -(b+b)),add_neg_cancel,add_zero]

def ffO6AgePair (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x y : V p) : F :=
    let h := fun k => B p x (ffO6SymmetricEnergy p g (ffO6TaperWeight r k) k y)
    h (m+m)+h (m+m)+ -h m

local notation "J" => ffO6AgePair

theorem ff_o6_age_pair_out (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) (x : V p) :
    J p g r m x (X p g j) = ffO6ArmLevel r j * B p x (X p g j) := by
    unfold ffO6AgePair
    dsimp only
    rw [ff_o6_taper_energy_level p g r hr (m+m) j (TreeN.le_trans hj (TreeN.le_add m m)),
        ff_o6_taper_energy_level p g r hr m j hj,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,← ff_o6_age_cancel_error r m j hm,
        right_distrib,right_distrib,neg_mul]

theorem ff_o6_age_actual_read (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) :
    J p g r m (X p g j) (X p g j) = ffO6ArmLevel r j := by
    rw [ff_o6_age_pair_out p g r hr m j hm hj,ff_o6_lateral_unit,mul_one]

private theorem age_inlet_zero (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (m j : TreeN) : ffO6WeightedWindow p g w v m (Y p g j) = Z p := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        change A p (ffO6WeightedWindow p g w v m (Y p g j)) (ffO6WindowEdge p g w v m (Y p g j)) = _
        rw [ih,omegaHaarCompletion_zero_add]
        have hh : g.out ≠ g.inlet := fun he => g.separate (congrArg Child.idx he)
        have hpair (k : TreeN) : B p (X p g k) (Y p g j) = 𝟘 :=
            ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet hh k j
        cases v
        · change S p (w m*B p (X p g m) (Y p g j)) (X p g (s m)) = _
          rw [hpair,mul_zero,omegaHaarCompletion_scale_zero]
        · change S p (w m*B p (X p g (s m)) (Y p g j)) (X p g m) = _
          rw [hpair,mul_zero,omegaHaarCompletion_scale_zero]

theorem ff_o6_age_pair_in (p : N) (g : FFLateralSite) (r : F) (m j : TreeN) (x : V p) :
    J p g r m x (Y p g j) = 𝟘 := by
    simp only [ffO6AgePair,ffO6SymmetricEnergy,age_inlet_zero,ff_o6_window_zero,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_o6_age_add (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x y z : V p) :
    J p g r m x (A p y z) = J p g r m x y + J p g r m x z := by
    have hh (k : TreeN) :
        B p x (ffO6SymmetricEnergy p g (ffO6TaperWeight r k) k (A p y z)) =
        B p x (ffO6SymmetricEnergy p g (ffO6TaperWeight r k) k y) +
        B p x (ffO6SymmetricEnergy p g (ffO6TaperWeight r k) k z) := by
        simp only [ffO6SymmetricEnergy,ff_o6_weighted_window_add,omegaHaarCompletion_pair_add_right]
        exact add_add_add_comm _ _ _ _
    simp only [ffO6AgePair,hh,neg_add]
    rw [add_add_add_comm (B p x _),add_add_add_comm]

theorem ff_o6_age_scale (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x y : V p) (a : F) :
    J p g r m x (S p a y) = a*J p g r m x y := by
    simp only [ffO6AgePair,ffO6SymmetricEnergy,ff_o6_weighted_window_scale,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,left_distrib,mul_neg]

inductive FFO6AgeSupport (p : N) (g : FFLateralSite) (m : TreeN) : V p → Prop where
    | inlet (j : TreeN) : FFO6AgeSupport p g m (Y p g j)
    | outlet (j : TreeN) (hj : TreeN.PathLT j m) : FFO6AgeSupport p g m (X p g j)
    | add {u v : V p} (hu : FFO6AgeSupport p g m u) (hv : FFO6AgeSupport p g m v) :
        FFO6AgeSupport p g m (A p u v)
    | scale (a : F) {u : V p} (hu : FFO6AgeSupport p g m u) : FFO6AgeSupport p g m (S p a u)

local notation "K" => ffComplexCut

private theorem age_cut_out (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (K g) (X p g j) = X p g j := ff_buffer_read_same p g.node g.arity g.out j

private theorem age_cut_in (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (K g) (Y p g j) = Z p := ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate j

theorem ff_o6_age_step_pair (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (m : TreeN)
    (hm : TreeN.PathLT o m) (x y : V p) (hy : FFO6AgeSupport p g m y) :
    J p g r m (T p g false x) (T p g false y) = J p g r m x y +
        r*(B p x (P p (K g) y)+B p (T p g false x) (P p (K g) (T p g false y))) := by
    induction hy with
    | inlet j =>
        cases j with
        | nil =>
            rw [show ([] : TreeN) = o from rfl,(ff_lateral_limit_arrows p g o).1,ff_o6_age_pair_out p g r hr m o hm
                (TreeN.zero_le m),ff_o6_age_pair_in,age_cut_in,age_cut_out,
                omegaHaarCompletion_pair_zero_right,zero_add,zero_add,ff_o6_vac_arm_zero]
        | cons h j =>
            cases h
            rw [show (UnitChild.only :: j : TreeN) = s j from rfl,(ff_lateral_limit_arrows p g j).2.2.1,ff_o6_age_pair_in,ff_o6_age_pair_in,
                age_cut_in,age_cut_in,omegaHaarCompletion_pair_zero_right,
                omegaHaarCompletion_pair_zero_right,zero_add,zero_add,mul_zero]
    | outlet j hj =>
        rw [age_cut_out,(ff_lateral_limit_arrows p g j).2.1,
            ff_o6_age_pair_out p g r hr m (s j) hm (TreeN.succ_le_of_lt hj),
            ff_o6_age_pair_out p g r hr m j hm (TreeN.le_of_lt hj),age_cut_out,
            ← (ff_lateral_limit_arrows p g j).2.1,ff_lateral_limit_pair,ff_o6_vac_arm_step,
            right_distrib,right_distrib,left_distrib]
    | add hu hv ihu ihv =>
        rw [ff_lateral_limit_add,ff_o6_age_add,ihu,ihv,ff_o6_age_add,
            omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            add_add_add_comm (B p x _),add_add_add_comm,← left_distrib]
    | scale a hu ih =>
        rw [ff_lateral_limit_scale,ff_o6_age_scale,ih,ff_o6_age_scale,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,← left_distrib,left_distrib a,← mul_assoc,
            mul_comm a r,mul_assoc]

private theorem age_cut_energy (p : N) (g : FFLateralSite) (x : V p) :
    B p x (P p (K g) x) = E p (P p (K g) x) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_idem]

theorem ff_o6_age_step (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (m : TreeN)
    (hm : TreeN.PathLT o m) (x : V p) (hx : FFO6AgeSupport p g m x) :
    J p g r m (T p g false x) (T p g false x) = J p g r m x x +
        r*(E p (P p (K g) x)+E p (P p (K g) (T p g false x))) := by
    rw [ff_o6_age_step_pair p g r hr m hm x x hx,age_cut_energy,age_cut_energy]

theorem ff_o6_age_fresh (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r) (m : TreeN)
    (hm : TreeN.PathLT o m) (x : V p) (hx : FFO6AgeSupport p g m x) :
    let c := E p (P p (K g) x)
    let b := B p (Y p g o) x
    J p g r m (T p g false x) (T p g false x) = J p g r m x x + r*(c+(c+b*b)) := by
    dsimp only
    rw [ff_o6_age_step p g r hr m hm x hx,ff_lateral_limit_capture_energy]

private theorem age_pos_cancel (r u v : F) (hr : 𝟘 < r) (h : r*u = r*v) : u = v := by
    apply TreeR.le_antisymm
    · apply TreeR.le_of_not_lt
      intro hh
      have hp := TreeR.mul_lt_mul_of_pos_left hr hh
      rw [h] at hp
      exact TreeR.lt_irrefl _ hp
    · apply TreeR.le_of_not_lt
      intro hh
      have hp := TreeR.mul_lt_mul_of_pos_left hr hh
      rw [h] at hp
      exact TreeR.lt_irrefl _ hp

theorem ff_o6_age_reconstruct_cut (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 < r) (m : TreeN)
    (hm : TreeN.PathLT o m) (x : V p) (hx : FFO6AgeSupport p g m x) (z : F) :
    J p g r m (T p g false x) (T p g false x) = J p g r m x x + r*(E p (P p (K g) x)+z) ↔
        z = E p (P p (K g) (T p g false x)) := by
    rw [ff_o6_age_step p g r (TreeR.le_of_lt hr) m hm x hx]
    constructor
    · intro h
      exact (add_left_cancel (age_pos_cancel r _ _ hr (add_left_cancel h))).symm
    · intro h
      rw [h]

theorem ff_o6_age_reconstruct_fresh (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 < r) (m : TreeN)
    (hm : TreeN.PathLT o m) (x : V p) (hx : FFO6AgeSupport p g m x) (z : F) :
    let c := E p (P p (K g) x)
    let b := B p (Y p g o) x
    J p g r m (T p g false x) (T p g false x) = J p g r m x x + r*(c+(c+z)) ↔ z = b*b := by
    dsimp only
    rw [ff_o6_age_reconstruct_cut p g r hr m hm x hx,ff_lateral_limit_capture_energy]
    exact ⟨fun h => add_left_cancel h,fun h => by rw [h]⟩

end LocalStar.Rootless
