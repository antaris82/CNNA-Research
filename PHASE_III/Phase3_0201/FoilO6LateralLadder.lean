import Phase3_0174.GenesisPairedLateralEntry
import ConsolidatedR84.SqrtTotal

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut

private abbrev ffO6Outlet (g : FFLateralSite) := ffBufferRead g.node g.arity g.out

def ffO6LateralLadder (p : N) (g : FFLateralSite) (reverse : Bool) (x : H p) : H p :=
    P p (ffO6Outlet g) (L p g reverse (P p (ffO6Outlet g) x))

private theorem ff_o6_lateral_out_fixed (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffO6Outlet g) (X p g j) = X p g j :=
    ff_buffer_read_same p g.node g.arity g.out j

theorem ff_o6_lateral_ladder_adjoint (p : N) (g : FFLateralSite) (x y : H p) :
    B p (ffO6LateralLadder p g false x) y = B p x (ffO6LateralLadder p g true y) := by
    unfold ffO6LateralLadder
    rw [omegaHaarCompletion_reminimize_selfAdjoint,ff_lateral_limit_adjoint,
        omegaHaarCompletion_reminimize_selfAdjoint]
    rfl

theorem ff_o6_lateral_ladder_raise (p : N) (g : FFLateralSite) (j : TreeN) :
    ffO6LateralLadder p g false (X p g j) = X p g (s j) := by
    unfold ffO6LateralLadder
    rw [ff_o6_lateral_out_fixed,(ff_lateral_limit_arrows p g j).2.1,ff_o6_lateral_out_fixed]

theorem ff_o6_lateral_ladder_lower (p : N) (g : FFLateralSite) (j : TreeN) :
    ffO6LateralLadder p g true (X p g (s j)) = X p g j := by
    unfold ffO6LateralLadder
    rw [ff_o6_lateral_out_fixed,(ff_lateral_limit_arrows p g j).2.2.2.2.1,ff_o6_lateral_out_fixed]

theorem ff_o6_lateral_ladder_lower_first (p : N) (g : FFLateralSite) :
    ffO6LateralLadder p g true (X p g o) = Z p := by
    unfold ffO6LateralLadder
    rw [ff_o6_lateral_out_fixed,(ff_lateral_limit_arrows p g o).2.2.2.1]
    exact ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate o

theorem ff_o6_lateral_ladder_zero (p : N) (g : FFLateralSite) (r : Bool) :
    ffO6LateralLadder p g r (Z p) = Z p := by
    have h := ff_lateral_limit_scale p g r 𝟘 (Z p)
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
    unfold ffO6LateralLadder
    rw [omegaHaarCompletion_reminimize_zero,h,omegaHaarCompletion_reminimize_zero]

def ffO6LateralLadderBracket (p : N) (g : FFLateralSite) (x : H p) : H p :=
    D p (ffO6LateralLadder p g true (ffO6LateralLadder p g false x))
        (ffO6LateralLadder p g false (ffO6LateralLadder p g true x))

theorem ff_o6_lateral_ladder_first_defect (p : N) (g : FFLateralSite) :
    ffO6LateralLadderBracket p g (X p g o) = X p g o := by
    unfold ffO6LateralLadderBracket
    rw [ff_o6_lateral_ladder_raise,ff_o6_lateral_ladder_lower,
        ff_o6_lateral_ladder_lower_first,ff_o6_lateral_ladder_zero]
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_o6_lateral_ladder_later_defect (p : N) (g : FFLateralSite) (j : TreeN) :
    ffO6LateralLadderBracket p g (X p g (s j)) = Z p := by
    unfold ffO6LateralLadderBracket
    rw [ff_o6_lateral_ladder_raise,ff_o6_lateral_ladder_lower,
        ff_o6_lateral_ladder_lower,ff_o6_lateral_ladder_raise]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem ff_o6_lateral_unit (p : N) (g : FFLateralSite) (j : TreeN) :
    B p (X p g j) (X p g j) = 𝟙 :=
    (ff_buffer_arm_gram p g.node g.arity g.out).1 j

theorem ff_o6_lateral_ladder_not_scalar (p : N) (g : FFLateralSite) (r : F) :
    ¬ (∀ j : TreeN, ffO6LateralLadderBracket p g (X p g j) = S p r (X p g j)) := by
    intro h
    have h0 := h o
    have h1 := h (s o)
    rw [ff_o6_lateral_ladder_first_defect] at h0
    rw [ff_o6_lateral_ladder_later_defect] at h1
    have t0 := congrArg (B p (X p g o)) h0
    have t1 := congrArg (B p (X p g (s o))) h1
    rw [omegaHaarCompletion_pair_scale_right,ff_o6_lateral_unit,mul_one] at t0
    rw [omegaHaarCompletion_pair_scale_right,ff_o6_lateral_unit,mul_one,omegaHaarCompletion_pair_zero_right] at t1
    exact TreeR.zero_ne_one (t1.trans t0.symm)

def ffO6LadderCount (j : TreeN) : F := ofQ (natCast (K := QStar) j)

private theorem ff_o6_ladder_count_succ (j : TreeN) :
    ffO6LadderCount (s j) = 𝟙+ffO6LadderCount j := by
    change ofQ ((𝟙 : QStar)+natCast j) = _
    rw [ofQ_add,ofQ_one]
    rfl

def ffO6UniformLadderGain (r : F) (w : TreeN → F) : Prop :=
    w o*w o = r ∧ ∀ j, w (s j)*w (s j) + -(w j*w j) = r

theorem ff_o6_ladder_gain_forced (r : F) (w : TreeN → F) (h : ffO6UniformLadderGain r w) (j : TreeN) :
    w j*w j = (ffO6LadderCount (s j))*r := by
    induction j with
    | nil =>
        rw [ff_o6_ladder_count_succ]
        change w o*w o = (𝟙+𝟘)*r
        rw [add_zero,one_mul]
        exact h.1
    | cons t j ih =>
        cases t
        change w (s j)*w (s j) = ffO6LadderCount (s (s j))*r
        have h0 := congrArg (fun z : F => z+w j*w j) (h.2 j)
        rw [add_assoc,neg_add_cancel,add_zero] at h0
        rw [h0,ih,ff_o6_ladder_count_succ (s j),right_distrib,one_mul]

def ffO6LadderWeight (r : F) (j : TreeN) : F :=
    r84C_sqrtR (ffO6LadderCount (s j)*r)

theorem ff_o6_ladder_weight_squares (r : F) (hr : 𝟘 ≤ r) (j : TreeN) :
    ffO6LadderWeight r j * ffO6LadderWeight r j = ffO6LadderCount (s j)*r := by
    unfold ffO6LadderWeight
    apply r84C_sqrtR_square
    have hc : (𝟘 : F) ≤ ffO6LadderCount (s j) := by
        change ofQ (𝟘 : QStar) ≤ ofQ (natCast (s j))
        exact TreeR.ofQ_le_ofQ (TOField.natCast_nonneg _)
    have h := TreeR.mul_le_mul_of_nonneg_left hc hr
    rw [mul_zero] at h
    exact h

private theorem ff_o6_ladder_scale_difference (p : N) (x : H p) (a b : F) :
    D p (S p a x) (S p b x) = S p (a+-b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem ff_o6_lateral_weighted_bracket_iff (p : N) (g : FFLateralSite) (up dn : H p → H p)
    (w : TreeN → F) (r : F)
    (hu : ∀ a x, up (S p a x) = S p a (up x))
    (hd : ∀ a x, dn (S p a x) = S p a (dn x))
    (hu0 : up (Z p) = Z p)
    (hra : ∀ j, up (X p g j) = S p (w j) (X p g (s j)))
    (hlo : ∀ j, dn (X p g (s j)) = S p (w j) (X p g j))
    (hlo0 : dn (X p g o) = Z p) :
    (∀ j, D p (dn (up (X p g j))) (up (dn (X p g j))) = S p r (X p g j)) ↔
        ffO6UniformLadderGain r w := by
    have hfirst : D p (dn (up (X p g o))) (up (dn (X p g o))) = S p (w o*w o) (X p g o) := by
        rw [hra,hd,hlo,omegaHaarCompletion_scale_mul,hlo0,hu0]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    have hlater (j : TreeN) :
        D p (dn (up (X p g (s j)))) (up (dn (X p g (s j)))) =
            S p (w (s j)*w (s j)+-(w j*w j)) (X p g (s j)) := by
        rw [hra,hd,hlo,omegaHaarCompletion_scale_mul,hlo,hu,hra,omegaHaarCompletion_scale_mul,
            ff_o6_ladder_scale_difference]
    have hscalar (j : TreeN) (a b : F) (hu : S p a (X p g j) = S p b (X p g j)) : a = b := by
        have h := congrArg (B p (X p g j)) hu
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,ff_o6_lateral_unit,
            mul_one,mul_one] at h
        exact h
    constructor
    · intro h
      have h0 := h o
      rw [hfirst] at h0
      refine ⟨hscalar o _ _ h0,?_⟩
      intro j
      have hj := h (s j)
      rw [hlater] at hj
      exact hscalar (s j) _ _ hj
    · intro h j
      cases j with
      | nil =>
          change D p (dn (up (X p g o))) (up (dn (X p g o))) = S p r (X p g o)
          rw [hfirst,h.1]
      | cons t j =>
          cases t
          change D p (dn (up (X p g (s j)))) (up (dn (X p g (s j)))) = S p r (X p g (s j))
          rw [hlater,h.2]

theorem ff_o6_canonical_sqrt_gains (r : F) (hr : 𝟘 ≤ r) :
    ffO6UniformLadderGain r (ffO6LadderWeight r) := by
    constructor
    · rw [ff_o6_ladder_weight_squares r hr,ff_o6_ladder_count_succ]
      change (𝟙+𝟘)*r = r
      rw [add_zero,one_mul]
    · intro j
      rw [ff_o6_ladder_weight_squares r hr,ff_o6_ladder_weight_squares r hr,
          ff_o6_ladder_count_succ (s j),right_distrib,one_mul,add_assoc,add_neg_cancel,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_adjoint
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_raise
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_lower
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_lower_first
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_zero
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_first_defect
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_later_defect
#print axioms LocalStar.Rootless.ff_o6_lateral_unit
#print axioms LocalStar.Rootless.ff_o6_lateral_ladder_not_scalar
#print axioms LocalStar.Rootless.ff_o6_ladder_gain_forced
#print axioms LocalStar.Rootless.ff_o6_ladder_weight_squares

#print axioms LocalStar.Rootless.ff_o6_lateral_weighted_bracket_iff
#print axioms LocalStar.Rootless.ff_o6_canonical_sqrt_gains
