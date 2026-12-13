import Phase3_0105.Memory
import Phase3_0118.RegionalAccess
import Phase3_0131.DetectorWindow

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "E" => omegaHaarCompletion_energy g
local notation "Z" => omegaHaarCompletion_zero g
local notation "D" => omegaHaarCompletion_difference g

abbrev p3dotCaptureOrbit (U : H → H) (x : H) (n : TreeN) : H :=
  cnnaMemory_iter g U n x

local notation "orbit" => p3dotCaptureOrbit g

theorem p3dot_capture_blank_orth_fixed (a : OmegaHaarAnchorIndex) (x y : H)
    (hx : P a x = Z) (hy : P a y = y) : B x y = 𝟘 := by
  calc
    B x y = B x (P a y) := congrArg (B x) hy.symm
    _ = B (P a x) y := (omegaHaarCompletion_reminimize_selfAdjoint g a x y).symm
    _ = 𝟘 := by rw [hx, omegaHaarCompletion_pair_zero_left]

theorem p3dot_capture_forward_fixed (a : OmegaHaarAnchorIndex) (U : H → H)
    (hU : ∀ z, P a z = z → P a (U z) = U z) (x : H)
    (h1 : P a (U x) = U x) (n : TreeN) :
    P a (orbit U x (TreeN.succ n)) = orbit U x (TreeN.succ n) := by
  induction n with
  | nil => exact h1
  | cons c n ih =>
    cases c
    exact hU _ ih

theorem p3dot_capture_orbit_pair (U : H → H)
    (hU : ∀ x y, B (U x) (U y) = B x y) (x y : H) (n : TreeN) :
    B (orbit U x n) (orbit U y n) = B x y := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change B (U (orbit U x n)) (U (orbit U y n)) = B x y
    rw [hU, ih]

theorem p3dot_capture_finite_orth (a : OmegaHaarAnchorIndex) (U : H → H)
    (hU : ∀ x y, B (U x) (U y) = B x y) (x y : H) (hx : P a x = Z)
    (n m : TreeN) (hnm : TreeN.PathLT n m)
    (hy : ∀ j, TreeN.PathLT TreeN.zero j → TreeN.PathLE j m → P a (orbit U y j) = orbit U y j) :
    B (orbit U x n) (orbit U y m) = 𝟘 := by
  induction n generalizing m with
  | nil =>
    exact p3dot_capture_blank_orth_fixed g a x _ hx (hy m hnm (TreeN.le_refl _))
  | cons c n ih =>
    cases c
    cases m with
    | nil => exact (TreeN.not_lt_zero _ hnm).elim
    | cons d m =>
      cases d
      change B (U (orbit U x n)) (U (orbit U y m)) = 𝟘
      rw [hU]
      have hh : TreeN.PathLT n m := by
        cases hnm with
        | succ_lt _ _ h => exact h
      apply ih m hh
      intro j hj hjm
      exact hy j hj (TreeN.le_trans hjm (TreeN.le_of_lt (TreeN.lt_succ_self m)))

theorem p3dot_capture_word_orth (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (x : H) (hx : P a x = Z) (n m : TreeN) (hnm : TreeN.PathLT n m)
    (hy : ∀ j, TreeN.PathLT TreeN.zero j → TreeN.PathLE j m →
      P a (orbit (r181ResponseEval g (p3dkPrimitiveWordExpr w)) x j) =
        orbit (r181ResponseEval g (p3dkPrimitiveWordExpr w)) x j) :
    B (orbit (r181ResponseEval g (p3dkPrimitiveWordExpr w)) x n)
      (orbit (r181ResponseEval g (p3dkPrimitiveWordExpr w)) x m) = 𝟘 :=
  p3dot_capture_finite_orth g a _ (p3dk_primitive_word_pair g w) x x hx n m hnm hy

theorem p3dot_capture_exact_energy (a : OmegaHaarAnchorIndex) (U : H → H)
    (hU : ∀ x y, B (U x) (U y) = B x y)
    (hkeep : ∀ z, P a z = z → P a (U z) = U z) (x : H)
    (h1 : P a (U x) = U x) (n : TreeN) :
    E (P a (orbit U x (TreeN.succ n))) = E x := by
  rw [p3dot_capture_forward_fixed g a U hkeep x h1 n, ← omegaHaarCompletion_pair_self,
    p3dot_capture_orbit_pair g U hU, omegaHaarCompletion_pair_self]

theorem p3dot_capture_detector_energy (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (U : H → H) (hU : ∀ x y, B (U x) (U y) = B x y)
    (hkeep : ∀ z, P a z = z → P a (U z) = U z) (x : H)
    (h1 : P a (U x) = U x) (n : TreeN) :
    r185VectorState g (orbit U x (TreeN.succ n)) (p3cxResponseLast g a d) = E x := by
  rw [p3ei_detector_last_inner g a d h, p3dot_capture_exact_energy g a U hU hkeep x h1 n]

theorem p3dot_capture_inward_defect (a : OmegaHaarAnchorIndex) (U : H → H)
    (hU0 : U (Z : H) = Z) (x : H)
    (hx : P a x = Z) (h1 : P a (U x) = U x) :
    D (P a (U x)) (U (P a x)) = U x := by
  rw [hx, hU0, h1]
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
    neg_zero, add_zero]

theorem p3dot_capture_involution_no_ingress (a : OmegaHaarAnchorIndex) (U : H → H)
    (hU : ∀ x, U (U x) = x)
    (hkeep : ∀ z, P a z = z → P a (U z) = U z) (x : H)
    (hx : P a x = Z) (h1 : P a (U x) = U x) : x = Z := by
  have h := hkeep (U x) h1
  rw [hU] at h
  exact h.symm.trans hx

theorem p3dot_capture_fixed_arity_no_ingress (a : OmegaHaarAnchorIndex)
    (b : TreeN) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ t, InL t w → p3czArityRegion b t) (x : H)
    (hkeep : ∀ z, P a z = z →
      P a (r181ResponseEval g (p3dkPrimitiveWordExpr w) z) =
        r181ResponseEval g (p3dkPrimitiveWordExpr w) z)
    (hx : P a x = Z)
    (h1 : P a (r181ResponseEval g (p3dkPrimitiveWordExpr w) x) =
        r181ResponseEval g (p3dkPrimitiveWordExpr w) x) : x = Z :=
  p3dot_capture_involution_no_ingress g a _ (p3dk_fixed_arity_word_involution g b w hw) hkeep x hx h1

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dotCaptureOrbit
#print axioms LocalStar.Rootless.p3dot_capture_blank_orth_fixed
#print axioms LocalStar.Rootless.p3dot_capture_forward_fixed
#print axioms LocalStar.Rootless.p3dot_capture_orbit_pair
#print axioms LocalStar.Rootless.p3dot_capture_finite_orth
#print axioms LocalStar.Rootless.p3dot_capture_word_orth
#print axioms LocalStar.Rootless.p3dot_capture_exact_energy
#print axioms LocalStar.Rootless.p3dot_capture_detector_energy
#print axioms LocalStar.Rootless.p3dot_capture_inward_defect

#print axioms LocalStar.Rootless.p3dot_capture_involution_no_ingress
#print axioms LocalStar.Rootless.p3dot_capture_fixed_arity_no_ingress
