import ClockAxis
import TreeCellCoordinates
import ClockReadoutBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock CNNA.ClockAxis CNNA.ClockReadoutBound CNNA.PaperFNativeSampling
namespace CNNA.NativeClockFilter

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "half" => c109Half

def coefficient : TreeN → QStar
  | [] => 𝟙
  | _::n => coefficient n * natCast (s (p3gTwice n)) * inv (natCast (p3gTwice (s n)) : QStar)

theorem coeff_positive (n : TreeN) : (𝟘 : QStar) < coefficient n := by
    induction n with
    | nil => exact TOField.zero_lt_one
    | cons a n ih =>
      cases a
      change 𝟘 < coefficient n * natCast (s (p3gTwice n)) * inv (natCast (p3gTwice (s n)) : QStar)
      exact TOField.mul_pos (TOField.mul_pos ih (TOField.natCast_pos (TreeN.zero_lt_succ _)))
        (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _)))

theorem coefficient_recurrence (n : TreeN) :
        coefficient (s n)*natCast (p3gTwice (s n)) =
          coefficient n * natCast (s (p3gTwice n)) := by
    change coefficient n * natCast (s (p3gTwice n)) *
      inv (natCast (p3gTwice (s n)) : QStar) * natCast (p3gTwice (s n)) = _
    have h : (inv (natCast (p3gTwice (s n)) : QStar))*natCast (p3gTwice (s n)) = 𝟙 :=
      inv_mul_cancel' (natCast_ne_zero_of_pos (show TreeN.PathLT o (p3gTwice (s n)) from TreeN.zero_lt_succ _))
    rw [mul_assoc,h,mul_one]

def scaleCoeff (n : TreeN) : F := ofQ (coefficient n)

theorem scaleCoeff_pos (n : TreeN) : 𝟘 < scaleCoeff n :=
    ofQ_lt_ofQ (coeff_positive n)

def power (d : F) : TreeN → F
  | [] => 𝟙
  | _::n => d*power d n

theorem power_nonnegative (d : F) (hd : 𝟘 ≤ d) (n : TreeN) : 𝟘 ≤ power d n := by
    induction n with
    | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
    | cons a n ih => exact c109_mul_nonneg hd ih

def factor (d : F) : TreeN → F
  | [] => 𝟙
  | _::n => factor d n+scaleCoeff (s n)*power d (s n)

theorem factor_lower (d : F) (hd : 𝟘 ≤ d) (n : TreeN) : 𝟙 ≤ factor d n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons a n ih =>
      have h := TreeR.add_le_add_left (factor d n)
        (c109_mul_nonneg (TreeR.le_of_lt (scaleCoeff_pos (s n))) (power_nonnegative d hd (s n)))
      rw [add_zero] at h
      exact TreeR.le_trans ih h

theorem factor_mono (d : F) (hd : 𝟘 ≤ d) (n : TreeN) : factor d n ≤ factor d (s n) := by
    have h := TreeR.add_le_add_left (factor d n)
      (c109_mul_nonneg (TreeR.le_of_lt (scaleCoeff_pos (s n))) (power_nonnegative d hd (s n)))
    rwa [add_zero] at h

def rate (p m : F) (n : TreeN) : F := m*factor (𝟙+ -(p*p+m*m)) n

theorem positive_reference (p m : F) (n : TreeN) (hm : 𝟘 < m)
        (h : 𝟘 ≤ 𝟙+ -(p*p+m*m)) (x : C) :
        𝟘 < rate p m n ∧
        read (S p m (factor (𝟙+ -(p*p+m*m)) n)) B x = rate p m n * r173RotationNorm x := by
    refine ⟨TreeR.mul_pos hm (TreeR.lt_of_lt_of_le TreeR.zero_lt_one (factor_lower _ h n)),?_⟩
    exact read_B _ _ _ _

theorem rate_mono (p m : F) (n : TreeN) (hm : 𝟘 ≤ m)
        (h : 𝟘 ≤ 𝟙+ -(p*p+m*m)) : rate p m n ≤ rate p m (s n) :=
    TreeR.mul_le_mul_of_nonneg_left hm (factor_mono _ h n)

theorem band_defect (b : TreeN) (q : C) (hq : r173RotationUnit q) :
        𝟙+ -(shift b q*shift b q+gap b*gap b) = traceHalf b q*traceHalf b q := by
    rw [← unit_symbol b q hq,add_assoc,add_neg_cancel,add_zero]

theorem actual_band_positive (b : TreeN) (q x : C) (hq : r173RotationUnit q) (n : TreeN) :
        𝟘 < rate (shift b q) (gap b) n ∧
        read (S (shift b q) (gap b) (factor (traceHalf b q*traceHalf b q) n)) B x =
          rate (shift b q) (gap b) n * r173RotationNorm x := by
    have h := positive_reference (shift b q) (gap b) n (gap_pos b)
      (by rw [band_defect b q hq]; exact omegaReal_square_nonneg _ ) x
    rw [band_defect b q hq] at h
    exact h

def sumN (f : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _::n => f n+sumN f n

theorem sum_nonnegative (f : TreeN → F) (n : TreeN) (h : ∀ i, 𝟘 ≤ f i) :
        𝟘 ≤ sumN f n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons a n ih => exact c109_add_nonneg (h n) ih

theorem sum_monotone (f : TreeN → F) (n : TreeN) (h : ∀ i, 𝟘 ≤ f i) :
        sumN f n ≤ sumN f (s n) := by
    have hh := TreeR.add_le_add_right (sumN f n) (h n)
    rwa [zero_add] at hh

theorem native_window (a : TreeN → Sample) (n : TreeN) :
        sumN (fun i => sampleRead (a i)) n =
        window ((CNNA.TreeCellCoordinates.prefixN n).map a) := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      change sampleRead (a n)+sumN (fun i => sampleRead (a i)) n =
        sampleRead (a n)+window ((CNNA.TreeCellCoordinates.prefixN n).map a)
      rw [ih]

theorem sum_enclosure (f g err : TreeN → F) (n : TreeN)
        (h : ∀ i, Enclosed (f i) (g i) (err i)) :
        Enclosed (sumN f n) (sumN g n) (sumN err n) := by
    induction n with
    | nil =>
      change Enclosed 𝟘 𝟘 𝟘
      unfold Enclosed
      rw [add_zero]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons a n ih => exact enclose_add (h n) ih

theorem sum_append (f : TreeN → F) (n k : TreeN) :
        sumN f (n+k) = sumN (fun j => f (n+j)) k+sumN f n := by
    induction k with
    | nil =>
      change sumN f (n+o) = 𝟘+sumN f n
      rw [TreeN.add_zero,zero_add]
    | cons a k ih =>
      cases a
      change sumN f (n+s k) = (f (n+k)+sumN (fun j => f (n+j)) k)+sumN f n
      rw [TreeN.add_succ]
      change f (n+k)+sumN f (n+k) = (f (n+k)+sumN (fun j => f (n+j)) k)+sumN f n
      rw [ih,add_assoc]

end CNNA.NativeClockFilter
