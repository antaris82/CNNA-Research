import Phase3_0001.Reduction
import TreeAnalysis.SupremumScope
-- CL-53 (claim e912ee52d1644049acca8ef095580056): accepted candidate C53Leakage.lean, body verbatim.

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "U" => omegaHaarCompletion_responseStep
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "C" => omegaHaarCompletion_commutator
local notation "R" => omegaHaarCompletion_reflection
local notation "τ" => omegaRealTwo

def c53Defect (p : N) (a d : OmegaHaarAnchorIndex) (x : V p) : F :=
  E p x + -E p (P p a (U p a d x))

def c53Exterior (p : N) (a d : OmegaHaarAnchorIndex) (x : V p) : V p :=
  D p (U p a d x) (P p a (U p a d x))

theorem c53_energy_split (p : N) (a d : OmegaHaarAnchorIndex) (x : V p) :
    c53Defect p a d x = E p (c53Exterior p a d x) := by
  have he := p3_projection_energy_split p (P p a)
    (omegaHaarCompletion_reminimize_selfAdjoint p a)
    (omegaHaarCompletion_reminimize_idem p a) (U p a d x)
  rw [omegaHaarCompletion_responseStep_energy] at he
  unfold c53Defect c53Exterior
  rw [← he,add_right_comm,add_neg_cancel,zero_add]


theorem c53_exterior_dark (p : N) (a d : OmegaHaarAnchorIndex) (x : V p) :
    P p a (c53Exterior p a d x) = omegaHaarCompletion_zero p := by
  unfold c53Exterior
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem c53_exterior_commutator (p : N) (a d : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = x) : c53Exterior p a d x = S p τ (C p a d x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold c53Exterior omegaHaarCompletion_responseStep omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_reminimize_reflection,
    omegaHaarCompletion_pair_reflection_right p a,omegaRealTwo_mul_eq_add,
    add_right_comm (_ + _) (-B p z (R p d x)),
    add_assoc (B p z (P p a (R p d x))) (B p z (P p a (R p d x)))
      (-B p z (P p a (R p d x))),add_neg_cancel,add_zero,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,hx]
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a z,
    omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_pair_reflection_right,
    omegaHaarCompletion_reminimize_selfAdjoint p a z,
    omegaHaarCompletion_reminimize_selfAdjoint p a z x,hx,
    add_sub_add_right,← mul_neg,← left_distrib]

theorem c53_defect_commutator (p : N) (a d : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = x) : c53Defect p a d x = (τ*τ) * E p (C p a d x) := by
  rw [c53_energy_split,c53_exterior_commutator p a d x hx,omegaHaarCompletion_energy_scale]


theorem c53_reversal_exterior_vector (p : N) (a d : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = x) :
    D p (U p a d x) (U p d a x) = S p τ (c53Exterior p a d x) := by
  rw [c53_exterior_commutator p a d x hx,omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_responseStep_antisym]

theorem c53_same_regional_readout (p : N) (a d : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = x) : P p a (U p a d x) = P p a (U p d a x) := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  rw [← omegaHaarCompletion_reminimize_difference,c53_reversal_exterior_vector p a d x hx,
    omegaHaarCompletion_reminimize_scale,c53_exterior_dark,omegaHaarCompletion_scale_zeroVector]

theorem c53_reversal_defect (p : N) (a d : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = x) :
    E p (D p (U p a d x) (U p d a x)) = (τ*τ) * c53Defect p a d x := by
  rw [omegaHaarCompletion_responseStep_antisym,omegaHaarCompletion_energy_scale,
    c53_defect_commutator p a d x hx,mul_assoc]



theorem c53_no_loss_iff_same_order (p : N) (a d : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = x) : c53Defect p a d x = 𝟘 ↔ U p a d x = U p d a x := by
  rw [c53_energy_split,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_definite,
    c53_exterior_commutator p a d x hx,omegaHaarCompletion_responseStep_reverse_eq_iff]
  constructor
  · intro hs
    apply (omegaHaarCompletion_scale_four_zero_iff p (C p a d x)).mp
    rw [← omegaHaarCompletion_scale_mul,hs,omegaHaarCompletion_scale_zeroVector]
  · intro hs
    rw [hs,omegaHaarCompletion_scale_zeroVector]

theorem c53_identical_dark_defect (p : N) (a : OmegaHaarAnchorIndex) (x : V p)
    (hx : P p a x = omegaHaarCompletion_zero p) : c53Defect p a a x = E p x := by
  unfold c53Defect omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_involution,hx,
    ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_zero p),
    omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

theorem c53_angle_scale (p : N) (a d : OmegaHaarAnchorIndex) (l t : F) (x : V p)
    (h : OmegaHaarAngleMode p a d l x) : OmegaHaarAngleMode p a d l (S p t x) := by
  constructor
  · rw [omegaHaarCompletion_reminimize_scale,h.1]
  · have hs : omegaHaarAngle p a d (S p t x) = S p t (omegaHaarAngle p a d x) := by
      unfold omegaHaarAngle
      simp only [omegaHaarCompletion_reminimize_scale]
    rw [hs,h.2,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm]

def c53Leak (p : N) (b d : TreeN) (c : Child (r248Arity b)) (w : R248Word b) (t : F) : F :=
  c53Defect p (r249Base p b) (r249Deep p b d (c::w)) (S p t (r249Eta p b (c::w)))

def c53Gain (p : N) (b d : TreeN) (c : Child (r248Arity b)) (w : R248Word b) : F :=
  c53Defect p (r249Base p b) (r249Deep p b d (c::w)) (r249Eta p b (c::w))


theorem c53_gain_formula (p : N) (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) :
    let l := TreeR.ofQ (r249Lambda b d (Word.depth (c::w)))
    c53Gain p b d c w = ((τ*τ)*((𝟙 + -l)*l))*E p (r249Eta p b (c::w)) :=
  p3_sector_mode_defect p _ _ _ _ (r249_eta_angleMode p b d h (c::w))

theorem c53_gain_positive (p : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) : 𝟘 < c53Gain p b d c w :=
  p3_path_strict_loss p b d h c w

theorem c53_leak_formula (p : N) (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) (t : F) :
    c53Leak p b d c w t = c53Gain p b d c w * (t*t) := by
  have ha := r249_eta_angleMode p b d h (c::w)
  have hs := c53_angle_scale p _ _ _ t _ ha
  unfold c53Leak c53Gain c53Defect
  rw [p3_sector_mode_defect p _ _ _ _ hs,p3_sector_mode_defect p _ _ _ _ ha,
    omegaHaarCompletion_energy_scale]
  rw [mul_left_comm _ (t*t),mul_comm (t*t)]


theorem c53_actual_dark_boundary (p : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) :
    ∃ x : V p, P p (r249Base p b) x = omegaHaarCompletion_zero p ∧
      𝟘 < c53Defect p (r249Base p b) (r249Base p b) x ∧
      C p (r249Base p b) (r249Base p b) x = omegaHaarCompletion_zero p := by
  let a := r249Base p b
  let f := r249Deep p b d (c::w)
  let u := r249Eta p b (c::w)
  let x := c53Exterior p a f u
  have hx := c53_exterior_dark p a f u
  refine ⟨x,hx,?_,?_⟩
  · rw [c53_identical_dark_defect p a x hx]
    have z := c53_gain_positive p b d h c w
    change 𝟘 < c53Defect p a f u at z
    rw [c53_energy_split] at z
    exact z
  · unfold omegaHaarCompletion_commutator
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

end LocalStar.Rootless

