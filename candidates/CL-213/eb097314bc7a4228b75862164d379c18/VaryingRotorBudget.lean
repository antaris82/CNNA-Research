import NativeChord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric
open CNNA.NativePhaseLinear CNNA.NativePhaseCayley LocalStar.Rootless.NativeChord

namespace CNNA.VaryingRotorBudget

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne

structure Rotor where
  value : C
  unit : r173RotationUnit value
  oriented : 𝟘 ≤ value.2

def rotorProduct : List Rotor → C
  | [] => U
  | x :: xs => M x.value (rotorProduct xs)

def phaseProduct : List Rotor → C
  | [] => U
  | x :: xs => M (phase (chord x.value)) (phaseProduct xs)

def budget : List Rotor → F
  | [] => 𝟘
  | x :: xs => (chord x.value * chord x.value + chord x.value * chord x.value) + budget xs

def totalChord : List Rotor → F
  | [] => 𝟘
  | x :: xs => chord x.value + totalChord xs

def meshBound (δ : F) : List Rotor → Prop
  | [] => True
  | x :: xs => chord x.value ≤ δ ∧ meshBound δ xs

theorem rotorProduct_unit (xs : List Rotor) : r173RotationUnit (rotorProduct xs) := by
  induction xs with
  | nil => exact r173Rotation_one_unit
  | cons x xs ih => exact r173Rotation_mul_unit _ _ x.unit ih

theorem phaseProduct_unit (xs : List Rotor) : r173RotationUnit (phaseProduct xs) := by
  induction xs with
  | nil => exact r173Rotation_one_unit
  | cons x xs ih => exact r173Rotation_mul_unit _ _ (phase_unit _) ih

theorem single_error (x : Rotor) :
    dist x.value (phase (chord x.value)) ≤
      chord x.value * chord x.value + chord x.value * chord x.value := by
  apply TreeR.le_trans (dist_triangle _ (tangent (chord x.value)) _)
  rw [dist_symm (tangent (chord x.value)) (phase (chord x.value))]
  exact TreeR.add_le_add (chord_defect x.value x.unit x.oriented)
    (phase_defect _ (chord_nonneg _))

theorem product_error (xs : List Rotor) :
    dist (rotorProduct xs) (phaseProduct xs) ≤ budget xs := by
  induction xs with
  | nil =>
    change dist U U ≤ 𝟘
    rw [dist_self]
    exact TreeR.le_refl _
  | cons x xs ih =>
    change dist (M x.value (rotorProduct xs))
      (M (phase (chord x.value)) (phaseProduct xs)) ≤
      (chord x.value * chord x.value + chord x.value * chord x.value) + budget xs
    apply TreeR.le_trans (dist_triangle _
      (M (phase (chord x.value)) (rotorProduct xs)) _)
    rw [dist_mul_right _ _ _ (rotorProduct_unit xs),
      dist_mul_left _ _ _ (phase_unit _)]
    exact TreeR.add_le_add (single_error x) ih

theorem budget_mesh (δ : F) (xs : List Rotor) (h : meshBound δ xs) :
    budget xs ≤ (δ + δ) * totalChord xs := by
  induction xs with
  | nil =>
    change (𝟘 : F) ≤ (δ + δ) * 𝟘
    rw [mul_zero]
    exact TreeR.le_refl _
  | cons x xs ih =>
    change chord x.value ≤ δ ∧ meshBound δ xs at h
    change (chord x.value * chord x.value + chord x.value * chord x.value) +
      budget xs ≤ (δ + δ) * (chord x.value + totalChord xs)
    rw [left_distrib, right_distrib δ δ]
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (chord_nonneg x.value) h.1
    rw [mul_comm (chord x.value) δ] at h₁
    exact TreeR.add_le_add (TreeR.add_le_add h₁ h₁) (ih h.2)

theorem product_mesh (δ : F) (xs : List Rotor) (h : meshBound δ xs) :
    dist (rotorProduct xs) (phaseProduct xs) ≤ (δ + δ) * totalChord xs :=
  TreeR.le_trans (product_error xs) (budget_mesh δ xs h)

theorem product_mesh_bounded (δ B : F) (xs : List Rotor) (hδ : 𝟘 ≤ δ)
    (h : meshBound δ xs) (hB : totalChord xs ≤ B) :
    dist (rotorProduct xs) (phaseProduct xs) ≤ (δ + δ) * B :=
  TreeR.le_trans (product_mesh δ xs h)
    (TreeR.mul_le_mul_of_nonneg_left (TreeR.add_le_add hδ hδ |> fun he => by
      rw [zero_add] at he
      exact he) hB)

theorem distance_vanishes (xs : TreeN → List Rotor) (δ : TreeN → F) (B : F)
    (hδ : ∀ i, 𝟘 ≤ δ i) (hmesh : ∀ i, meshBound (δ i) (xs i))
    (hB : ∀ i, totalChord (xs i) ≤ B) (hzero : ConvergesTo δ 𝟘) :
    ConvergesTo (fun i => dist (rotorProduct (xs i)) (phaseProduct (xs i))) 𝟘 := by
  have hc := TreeR.converges_mul (omegaRealConverges_constant (B + B)) hzero
  rw [mul_zero] at hc
  intro k
  obtain ⟨j, hj⟩ := hc k
  refine ⟨j, fun i hi => ?_⟩
  have hb := product_mesh_bounded (δ i) B (xs i) (hδ i) (hmesh i) (hB i)
  rw [right_distrib, mul_comm (δ i) B, ← right_distrib] at hb
  exact ⟨TreeR.le_trans hb (hj i hi).1,
    c109_add_nonneg (dist_nonneg _ _) (CNNA.NativePhaseCompare.eps_nonnegR k)⟩

end CNNA.VaryingRotorBudget
