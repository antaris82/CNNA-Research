import Phase3_0212.CL106Phase
-- CL-106 (claim 7664d8ce0410446488033018bc2bb342): accepted candidate file candidates/CL-106/7664d8ce0410446488033018bc2bb342/CL106Covariance.lean, body verbatim; integrated as native module Phase3_0212.CL106Covariance; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless
open SComplex

local notation "F" => TreeR QStar
local notation "Z" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "J" => r173RotationInv
local notation "D" => r173RotationNorm
local notation "N" => OmegaNode TreeN.zero
local notation "two" => ((𝟙 : F) + 𝟙)

def c106Add (z w : Z) : Z := (z.1+w.1,z.2+w.2)
def c106Diff (z w : Z) : Z := (z.1+ -w.1,z.2+ -w.2)

theorem c106_mul_add_right (x y z : Z) : M (c106Add x y) z = c106Add (M x z) (M y z) := by
    apply Prod.ext
    · change (x.1+y.1)*z.1 + -((x.2+y.2)*z.2) =
          (x.1*z.1 + -(x.2*z.2)) + (y.1*z.1 + -(y.2*z.2))
      rw [right_distrib, right_distrib, neg_add, add_add_add_comm]
    · change (x.2+y.2)*z.1 + (x.1+y.1)*z.2 = (x.2*z.1+x.1*z.2)+(y.2*z.1+y.1*z.2)
      rw [right_distrib, right_distrib, add_add_add_comm]

theorem c106_parallelogram (z w : Z) :
    D (c106Add z w) + D (c106Diff z w) = two*(D z + D w) := by
    let x := PE.var TreeN.zero
    let y := PE.var TreeN.one
    let u := PE.var (TreeN.succ TreeN.one)
    let v := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have hc : polyCheck ((x+u)*(x+u)+(y+v)*(y+v)+((x+ -u)*(x+ -u)+(y+ -v)*(y+ -v)))
        ((PE.one+PE.one)*((x*x+y*y)+(u*u+v*v))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [z.1,z.2,w.1,w.2]) hc

theorem c106_cross_separate (u v z w : Z) :
    c106Cross (M u z) (M v w) = M (c106Cross u v) (c106Cross z w) := by
    unfold c106Cross
    rw [c106_conj_mul, c106_mul_four]

theorem c106_sum_relative_norm (u v : Z) (hv : r173RotationUnit v) :
    D (c106Add r173RotationOne (c106Cross u v)) = D (c106Add u v) := by
    have hh : c106Add r173RotationOne (c106Cross u v) = M (c106Add u v) (J v) := by
        rw [c106_mul_add_right, r173Rotation_mul_inv v hv]
        unfold c106Cross
        apply Prod.ext
        · exact add_comm (_ : F) _
        · exact add_comm (_ : F) _
    rw [hh, r173Rotation_norm_mul, show D (J v) = 𝟙 from r173Rotation_inv_unit v hv, mul_one]

theorem c106_four_det (u v z w : Z) (hu : r173RotationUnit u) (hv : r173RotationUnit v) :
    (two*two)*(D z*D w) +
        -D (c106Add (c106Cross z w) (c106Cross (M u z) (M v w))) =
    (D z*D w)*D (c106Diff u v) := by
    have hpar := c106_parallelogram u v
    change D u = 𝟙 at hu
    change D v = 𝟙 at hv
    rw [hu,hv] at hpar
    rw [c106_cross_separate]
    have hl : c106Add (c106Cross z w) (M (c106Cross u v) (c106Cross z w)) =
        M (c106Add r173RotationOne (c106Cross u v)) (c106Cross z w) := by
        rw [c106_mul_add_right, r173Rotation_mul_comm r173RotationOne, r173Rotation_mul_one]
    rw [hl]
    rw [r173Rotation_norm_mul, c106_sum_relative_norm u v hv, c106_cross_norm]
    rw [← hpar, right_distrib, add_comm (D (c106Add u v) * (D z*D w)),
        add_assoc, add_neg_cancel, add_zero, mul_comm]

theorem c106_actual_four_det (p : N) (b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (z w : Z) :
    (two*two)*(D z*D w) +
        -D (c106Add (c106Cross z w) (c106Cross (c106ActualRead p b c TreeN.one z)
          (c106ActualRead p d e TreeN.one w))) =
    (D z*D w)*D (c106Diff (ffFoilAdjacentCoord b) (ffFoilAdjacentCoord d)) := by
    rw [c106_actual_read, c106_actual_read, r240_power_one, r240_power_one]
    exact c106_four_det _ _ z w (r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b c))
        (r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes d e))

def c106Inner {ι : Type} (idx : List ι) (x y : ι → Z) : Z :=
    (sumRL idx (fun j => (c106Cross (x j) (y j)).1),
     sumRL idx (fun j => (c106Cross (x j) (y j)).2))

def c106CovarianceForm {ι : Type} (idx : List ι) (L : List (ι → Z)) (t : ι → Z) : F :=
    sumRL L (fun z => D (c106Inner idx t z))

theorem c106_norm_nonneg (z : Z) : 𝟘 ≤ D z := by
    have h := TreeR.add_le_add (omegaReal_square_nonneg z.1) (omegaReal_square_nonneg z.2)
    rw [zero_add] at h
    exact h

theorem c106_form_nonneg {ι : Type} (idx : List ι) (L : List (ι → Z)) (t : ι → Z) :
    𝟘 ≤ c106CovarianceForm idx L t :=
    sumRL_nonneg L (fun z _ => c106_norm_nonneg (c106Inner idx t z))

theorem c106_form_kernel {ι : Type} (idx : List ι) (L : List (ι → Z)) (t : ι → Z) :
    c106CovarianceForm idx L t = 𝟘 ↔ ∀ z, InL z L → D (c106Inner idx t z) = 𝟘 := by
    constructor
    · intro h
      induction L with
      | nil => intro z hz; exact hz.elim
      | cons a L ih =>
          change D (c106Inner idx t a) + c106CovarianceForm idx L t = 𝟘 at h
          have ha : 𝟘 ≤ D (c106Inner idx t a) := c106_norm_nonneg _
          have ht : 𝟘 ≤ c106CovarianceForm idx L t := c106_form_nonneg idx L t
          have h1 := TreeR.add_le_add_left (D (c106Inner idx t a)) ht
          have h2 := TreeR.add_le_add_right (c106CovarianceForm idx L t) ha
          rw [add_zero,h] at h1
          rw [zero_add,h] at h2
          intro z hz
          cases hz with
          | inl he => subst z; exact TreeR.le_antisymm h1 ha
          | inr hz' => exact ih (TreeR.le_antisymm h2 ht) z hz'
    · intro h
      exact sumRL_eq_zero L h

theorem c106_kernel_shrinks {ι : Type} (idx : List ι) (L L' : List (ι → Z))
    (h : ∀ z, InL z L → InL z L') (t : ι → Z) (hz : c106CovarianceForm idx L' t = 𝟘) :
    c106CovarianceForm idx L t = 𝟘 :=
    (c106_form_kernel idx L t).mpr
        (fun z hz' => (c106_form_kernel idx L' t).mp hz z (h z hz'))

end LocalStar.Rootless
