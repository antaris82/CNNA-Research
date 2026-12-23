import Unit16FRelay
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

def vac : (n : TreeN) → Bank p n
  | [] => (Z p,Z p)
  | _::n => (vac n,vac n)

def path (i : Bool) : (n : TreeN) → V p → Bank p n
  | [],x => x
  | _::n,x => bif i then (vac p n,path i n x) else (path i n x,vac p n)

def extend (n : TreeN) (x : Bank p u) : Bank p (s n) :=
  (path p false n x.1,path p false n x.2)

theorem path_dark (i : Bool) (n : TreeN) : path p i n (vac p o) = vac p n := by
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases i <;> exact Prod.ext (by first | exact ih | rfl) (by first | exact ih | rfl)

theorem vac_sum (n : TreeN) : addBank p n (vac p n) (vac p n) = vac p n := by
  induction n with
  | nil => exact Prod.ext (omegaHaarCompletion_add_zero p (Z p)) (omegaHaarCompletion_add_zero p (Z p))
  | cons j n ih => exact Prod.ext ih ih

theorem vac_scalar (q : C) (n : TreeN) : scale p q n (vac p n) = vac p n := by
  induction n with
  | nil =>
    change externalScalar p q (Z p,Z p) = (Z p,Z p)
    simp only [externalScalar,r169Frame,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
  | cons j n ih => exact Prod.ext ih ih

theorem vac_inner (n : TreeN) (x : Bank p n) : form p n x (vac p n) = (𝟘,𝟘) := by
  induction n with
  | nil =>
    change V p at x
    change externalHermitian p x (Z p,Z p) = (𝟘,𝟘)
    simp only [externalHermitian_coordinates,omegaHaarCompletion_pair_zero_right,
      add_zero,neg_zero]
  | cons j n ih =>
    change join (form p n x.1 (vac p n)) (form p n x.2 (vac p n)) = _
    rw [ih,ih]
    exact Prod.ext (add_zero _) (add_zero _)

theorem inner_vac (n : TreeN) (x : Bank p n) : form p n (vac p n) x = (𝟘,𝟘) := by
  induction n with
  | nil =>
    change V p at x
    change externalHermitian p (Z p,Z p) x = (𝟘,𝟘)
    simp only [externalHermitian_coordinates,omegaHaarCompletion_pair_zero_left,
      add_zero,neg_zero]
  | cons j n ih =>
    change join (form p n (vac p n) x.1) (form p n (vac p n) x.2) = _
    rw [ih,ih]
    exact Prod.ext (add_zero _) (add_zero _)

theorem path_pair (i : Bool) (n : TreeN) (x y : V p) :
    form p n (path p i n x) (path p i n y) = externalHermitian p x y := by
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases i
    · change join (form p n (path p false n x) (path p false n y)) (form p n (vac p n) (vac p n)) = _
      rw [ih,vac_inner]
      exact Prod.ext (add_zero _) (add_zero _)
    · change join (form p n (vac p n) (vac p n)) (form p n (path p true n x) (path p true n y)) = _
      rw [ih,vac_inner]
      exact Prod.ext (zero_add _) (zero_add _)

theorem path_sum (n : TreeN) (x y : V p) :
    path p false n (plus p x y) = addBank p n (path p false n x) (path p false n y) := by
  induction n with
  | nil => rfl
  | cons j n ih => exact Prod.ext ih (vac_sum p n).symm

theorem path_scalar (q : C) (n : TreeN) (x : V p) :
    path p false n (externalScalar p q x) = scale p q n (path p false n x) := by
  induction n with
  | nil => rfl
  | cons j n ih => exact Prod.ext ih (vac_scalar p q n).symm

theorem linear_extension (n : TreeN) :
    (∀ x y, extend p n (addBank p u x y) = addBank p (s n) (extend p n x) (extend p n y)) ∧
    (∀ q x, extend p n (scale p q u x) = scale p q (s n) (extend p n x)) ∧
    (∀ x y, form p (s n) (extend p n x) (extend p n y) = form p u x y) := by
  refine ⟨fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
  · exact Prod.ext (path_sum p n x.1 y.1) (path_sum p n x.2 y.2)
  · exact Prod.ext (path_scalar p q n x.1) (path_scalar p q n x.2)
  · exact congr (congrArg join (path_pair p false n x.1 y.1)) (path_pair p false n x.2 y.2)

end CNNA.PaperEUnit.Cascade
