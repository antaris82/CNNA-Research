import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import Phase3_0187.GenesisDRPStepLemmas

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => omegaHaarAngle
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "pw" => ffDRPLoadPower

theorem ff_foil_angle_add (p : N) (a d : OmegaHaarAnchorIndex) (x y : H p) :
    C p a d (A p x y) = A p (C p a d x) (C p a d y) := by
  unfold omegaHaarAngle
  simp only [omegaHaarCompletion_reminimize_add]

theorem ff_foil_angle_scale (p : N) (a d : OmegaHaarAnchorIndex) (r : F) (x : H p) :
    C p a d (S p r x) = S p r (C p a d x) := by
  unfold omegaHaarAngle
  simp only [omegaHaarCompletion_reminimize_scale]

theorem ff_foil_angle_two_mode_orbit (p : N) (a d : OmegaHaarAnchorIndex) (u v : H p)
    (l x y : F) (hu : C p a d u = u) (hv : C p a d v = S p l v) (n : TreeN) :
    UnaryPath.iterate (C p a d) n (A p (S p x u) (S p y v)) =
      A p (S p x u) (S p (y*pw l n) v) := by
  induction n with
  | nil =>
      change A p (S p x u) (S p y v) = A p (S p x u) (S p (y*𝟙) v)
      rw [mul_one]
  | cons k n ih =>
      cases k
      change C p a d (UnaryPath.iterate (C p a d) n (A p (S p x u) (S p y v))) =
        A p (S p x u) (S p (y*(pw l n*l)) v)
      rw [ih,ff_foil_angle_add,ff_foil_angle_scale,ff_foil_angle_scale,hu,hv,
        omegaHaarCompletion_scale_mul,mul_assoc]

theorem ff_foil_r249_modes (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (rho : R248Word b) (j : Child (r248Arity b)) :
    let pi := c :: rho
    let u := r249Eval p b pi j
    let v := r249Eta p b pi
    C p (r249Base p b) (r249Deep p b d pi) u = u ∧
    C p (r249Base p b) (r249Deep p b d pi) v = S p (r249CL b d pi) v ∧
    B p u v = 𝟘 ∧ B p u u = 𝟙 ∧ v ≠ omegaHaarCompletion_zero p := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := r249C_block_below p b d (TreeN.le_of_lt hlt) (c::rho) []
      (r249Amplitude b j) (r249_amp_balanced b j)
  change C p (r249Base p b) (r249Deep p b d (c::rho)) (r249Eval p b (c::rho) j) =
    S p 𝟙 (r249Eval p b (c::rho) j) at h₁
  rw [omegaHaarCompletion_scale_one] at h₁
  change B p (r249Eval p b (c::rho) j) (r249Eta p b (c::rho)) = 𝟘 at h₂
  exact ⟨h₁,r249_eta_eigen p b d (TreeN.le_of_lt hlt) (c::rho),h₂,
    r249_eval_unit p b (c::rho) j,r249_eta_nonzero p b c rho⟩

theorem ff_foil_r249_spectral_orbit (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (rho : R248Word b) (j : Child (r248Arity b)) (x y : F) (n : TreeN) :
    let pi := c :: rho
    let u := r249Eval p b pi j
    let v := r249Eta p b pi
    UnaryPath.iterate (C p (r249Base p b) (r249Deep p b d pi)) n (A p (S p x u) (S p y v)) =
      A p (S p x u) (S p (y*pw (r249CL b d pi) n) v) := by
  dsimp only
  have h := ff_foil_r249_modes p b d hlt c rho j
  exact ff_foil_angle_two_mode_orbit p _ _ _ _ _ x y h.1 h.2.1 n

theorem ff_foil_r249_damping_range (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (rho : R248Word b) :
    (𝟘 : F) < r249CL b d (c::rho) ∧ r249CL b d (c::rho) < 𝟙 := by
  constructor
  · rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (r249C_lambda_pos b d hlt c rho)
  · rw [← TreeR.ofQ_one]
    exact TreeR.ofQ_lt_ofQ (r249C_lambda_lt_one b d (TreeN.le_of_lt hlt) (Word.depth (c::rho)))

theorem ff_foil_normalized_weight_complement (a b w : F) (h : w*(a+b) = a) :
    (𝟙 + -w)*(a+b) = b := by
  rw [right_distrib,one_mul,neg_mul,h,add_comm a b,add_assoc,add_neg_cancel,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_angle_add
#print axioms LocalStar.Rootless.ff_foil_angle_scale
#print axioms LocalStar.Rootless.ff_foil_angle_two_mode_orbit
#print axioms LocalStar.Rootless.ff_foil_r249_modes
#print axioms LocalStar.Rootless.ff_foil_r249_spectral_orbit
#print axioms LocalStar.Rootless.ff_foil_r249_damping_range
#print axioms LocalStar.Rootless.ff_foil_normalized_weight_complement
