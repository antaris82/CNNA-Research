import Phase3_0115.RegionalCoherence
import Phase3_0124.SideProjectionLaws

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "st" => r185VectorState g
local notation "A" => omegaHaarCompletion_add g
local notation "N" => omegaHaarCompletion_neg g
local notation "E" => omegaHaarCompletion_energy g

theorem p3dz_joint_hadamard_zero (x y : H) (X : R181ResponseAlgebra g) (k : TreeR QStar)
    (hx : st x X = 𝟘) (hy : st y X = 𝟘) :
    k * st (A x y) X + k * st (A x (N y)) X = 𝟘 := by
  have h := cnna113_hadamard_mixture g x y k X
  unfold cnna113CoherentRead cnna113MixtureRead at h
  simp only [hx,hy,zero_add,mul_zero] at h
  exact h

theorem p3dz_joint_nonaffine (x y : H) (X : R181ResponseAlgebra g) (k j : TreeR QStar)
    (hx : st x X = 𝟘) (hy : st y X = 𝟘) (hj : 𝟘 < j)
    (hp : k * st (A x y) X = j) (hm : k * st (A x (N y)) X = j) : False := by
  have h := p3dz_joint_hadamard_zero g x y X k hx hy
  rw [hp,hm] at h
  have h' := TreeR.add_lt_add_right j hj
  rw [zero_add,h] at h'
  exact (TreeR.not_lt_of_le (TreeR.le_of_lt hj)) h'

theorem p3dz_two_region_signal (a b : OmegaHaarAnchorIndex) (h : R251EdgeDisjoint a b)
    (x y : H) (hx : P a x = x) (hy : P b y = y) :
    P a (A x y) = x ∧ P b (A x y) = y := by
  have hxy : P a y = Z := by
    calc
      _ = P a (P b y) := congrArg (P a) hy.symm
      _ = _ := omegaHaarCompletion_reminimize_disjoint_zero g a b y h
  have hyx : P b x = Z := by
    calc
      _ = P b (P a x) := congrArg (P b) hx.symm
      _ = _ := omegaHaarCompletion_reminimize_disjoint_zero g b a x (fun e => (h e).symm)
  constructor
  · rw [omegaHaarCompletion_reminimize_add,hx,hxy,omegaHaarCompletion_add_zero]
  · rw [omegaHaarCompletion_reminimize_add,hyx,hy,omegaHaarCompletion_zero_add]

theorem p3dz_side_null_iff (c b : TreeN) (hc : c ≠ TreeN.zero) (x : H) :
    p3duSideLayer g c b hc x = Z ↔ ∀ z, P (p3iwSideAnchor c b hc z) x = Z := by
  constructor
  · intro h z
    let n := TreeZ.absN z
    have hn := p3iw_side_cuts_cover c b hc z n (TreeN.le_refl n)
    have he := p3dv_side_member g c b hc n _ hn x
    rw [h,omegaHaarCompletion_reminimize_zero] at he
    exact he.symm
  · intro h
    apply omegaHaarCompletion_limit_unique g (fun n => p3dsLayerSum g (p3iwSideCuts c b hc n) x)
    · exact p3du_side_converges g c b hc x
    · have he (n : TreeN) : p3dsLayerSum g (p3iwSideCuts c b hc n) x = Z := by
        induction n with
        | nil =>
          apply p3ds_layer_zero_of
          intro a ha
          rcases ha with ha | ha
          · subst a
            exact h _
          · exact ha.elim
        | cons d n ih =>
          change p3dsLayerSum g (appL (p3iwSideCuts c b hc n) (p3iwSidePair c b hc n)) x = Z
          rw [p3dt_layer_append,ih]
          have hp : p3dsLayerSum g (p3iwSidePair c b hc n) x = Z := by
            apply p3ds_layer_zero_of
            intro a ha
            rcases ha with ha | ha
            · subst a
              exact h _
            · rcases ha with ha | ha
              · subst a
                exact h _
              · exact ha.elim
          rw [hp,omegaHaarCompletion_zero_add]
      exact p3c_eventual_constant_converges g _ Z TreeN.zero (fun n _ => he n)

theorem p3dz_side_image_iff (c b : TreeN) (hc : c ≠ TreeN.zero) (x : H) :
    p3duSideLayer g c b hc x = x ↔
      ∀ y : H, (∀ z, P (p3iwSideAnchor c b hc z) y = Z) → B y x = 𝟘 := by
  let F := p3duSideLayer g c b hc
  constructor
  · intro hx y hy
    have hz : F y = Z := (p3dz_side_null_iff g c b hc y).mpr hy
    calc
      B y x = B y (F x) := congrArg (B y) hx.symm
      _ = B (F y) x := (p3dv_side_selfAdjoint g c b hc y x).symm
      _ = 𝟘 := by rw [hz,omegaHaarCompletion_pair_zero_left]
  · intro h
    let r := omegaHaarCompletion_difference g x (F x)
    have hz (z : TreeZ) : P (p3iwSideAnchor c b hc z) r = Z := by
      let n := TreeZ.absN z
      have hm := p3dv_side_member g c b hc n _
        (p3iw_side_cuts_cover c b hc z n (TreeN.le_refl n)) x
      change P (p3iwSideAnchor c b hc z) (omegaHaarCompletion_difference g x (F x)) = Z
      rw [omegaHaarCompletion_reminimize_difference,hm]
      exact (omegaHaarCompletion_difference_zero_iff g _ _).mpr rfl
    have hp := h r hz
    have hq : B r (F x) = 𝟘 := p3dv_side_residual_pair g c b hc x x
    have hr : B r r = 𝟘 := by
      change B r (omegaHaarCompletion_difference g x (F x)) = 𝟘
      rw [omegaHaarCompletion_pair_difference_right,hp,hq,neg_zero,add_zero]
    exact ((omegaHaarCompletion_difference_zero_iff g x (F x)).mp
      ((omegaHaarCompletion_pair_definite g r).mp hr)).symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dz_joint_hadamard_zero
#print axioms LocalStar.Rootless.p3dz_joint_nonaffine
#print axioms LocalStar.Rootless.p3dz_two_region_signal
#print axioms LocalStar.Rootless.p3dz_side_null_iff

#print axioms LocalStar.Rootless.p3dz_side_image_iff
