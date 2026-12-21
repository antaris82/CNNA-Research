import ModeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock CNNA.PaperFNativeSampling
namespace CNNA.ClockAxis

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm

def B (x : C) : C := (x.2,x.1)
def Z (x : C) : C := (x.1,-x.2)
def S (p m f : F) (x : C) : C := scale f (central p m x)
def dot (x y : C) : F := x.1*y.1+x.2*y.2
def symmRead (A L : C → C) (x : C) : C :=
    scale c109Half (cadd (A (L x)) (L (A x)))
def read (A L : C → C) (x : C) := dot x (symmRead A L x)

private theorem half_twice (x : F) : c109Half*(x+x) = x := by
    rw [left_distrib,← right_distrib,c109_half_double,one_mul]

theorem axes_orthogonal (x : C) : symmRead Z B x = czero := by
    unfold symmRead B Z scale cadd c106Add czero
    dsimp only
    rw [add_neg_cancel,neg_add_cancel,mul_zero]

theorem axis_B (p m f : F) (x : C) :
        symmRead (S p m f) B x = scale (m*f) x := by
    unfold symmRead S B scale central cadd c106Add
    dsimp only
    rw [← left_distrib,← left_distrib,add_comm (p*x.2),add_add_add_comm,
        add_neg_cancel,add_zero,add_comm (m*x.2) (-(p*x.1)),add_add_add_comm,
        neg_add_cancel,zero_add,left_distrib f,left_distrib f,half_twice,half_twice]
    simp only [mul_comm,mul_left_comm]

theorem axis_Z (p m f : F) (x : C) :
        symmRead (S p m f) Z x = scale (p*f) x := by
    unfold symmRead S Z scale central cadd c106Add
    dsimp only
    rw [mul_neg,mul_neg,neg_neg,← mul_neg f,← left_distrib,← left_distrib,
        neg_add,neg_neg,add_add_add_comm,neg_add_cancel,add_zero,
        add_add_add_comm,add_neg_cancel,zero_add,left_distrib f,left_distrib f,half_twice,half_twice]
    simp only [mul_comm,mul_left_comm]

theorem unit_rates (p m f : F) (h : (p*p+m*m)*(f*f) = 𝟙) :
        m*f*(m*f)+p*f*(p*f) = 𝟙 := by
    rw [mul_mul_mul_comm m f m,mul_mul_mul_comm p f p,← right_distrib,add_comm,h]

theorem dot_scale (x : C) (a : F) : dot x (scale a x) = a*D x := by
    unfold dot scale r173RotationNorm
    dsimp only
    rw [mul_comm x.1,mul_comm x.2,mul_assoc,mul_assoc,left_distrib]

theorem read_B (p m f : F) (x : C) : read (S p m f) B x = m*f*D x := by
    rw [read,axis_B,dot_scale]

theorem read_Z (p m f : F) (x : C) : read (S p m f) Z x = p*f*D x := by
    rw [read,axis_Z,dot_scale]

theorem read_circle (p m f : F) (h : (p*p+m*m)*(f*f) = 𝟙) (x : C) :
        read (S p m f) B x * read (S p m f) B x +
        read (S p m f) Z x * read (S p m f) Z x = D x*D x := by
    rw [read_B,read_Z,mul_mul_mul_comm (m*f) (D x) (m*f),
        mul_mul_mul_comm (p*f) (D x) (p*f),← right_distrib,unit_rates p m f h,one_mul]

structure Sample where
    p : F
    m : F
    f : F
    x : C
    hm : 𝟘 ≤ m
    hf : 𝟘 ≤ f

def sampleRead (a : Sample) : F := read (S a.p a.m a.f) B a.x

def window : List Sample → F
    | [] => 𝟘
    | a :: xs => sampleRead a + window xs

theorem sample_nonneg (a : Sample) : 𝟘 ≤ sampleRead a := by
    rw [sampleRead,read_B]
    have hn : 𝟘 ≤ D a.x := c109_add_nonneg (c109_mul_self_nonneg a.x.1) (c109_mul_self_nonneg a.x.2)
    have hh := TreeR.mul_le_mul_of_nonneg_left a.hm a.hf
    rw [mul_zero] at hh
    have hp := TreeR.mul_le_mul_of_nonneg_left hh hn
    rw [mul_zero] at hp
    exact hp

theorem window_nonneg (xs : List Sample) : 𝟘 ≤ window xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons x xs ih => exact c109_add_nonneg (sample_nonneg x) ih

theorem window_append (xs ys : List Sample) : window (xs ++ ys) = window xs + window ys := by
    induction xs with
    | nil => rw [List.nil_append,window,zero_add]
    | cons x xs ih => rw [List.cons_append,window,window,ih,add_assoc]

theorem window_mono (xs ys : List Sample) : window xs ≤ window (xs ++ ys) := by
    have h := TreeR.add_le_add_left (window xs) (window_nonneg ys)
    rw [add_zero,← window_append] at h
    exact h

theorem normalized_symbol (p m f : F) (x : C) :
        S p m f x = central (p*f) (m*f) x := by
    unfold S scale central
    dsimp only
    rw [left_distrib,left_distrib,mul_neg,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
        mul_comm f p,mul_comm f m]

theorem symbol_twice (p m f : F) (h : (p*p+m*m)*(f*f) = 𝟙) (x : C) :
        S p m f (S p m f x) = x := by
    rw [normalized_symbol,normalized_symbol,square_symbol,add_comm,unit_rates p m f h]
    unfold scale
    rw [one_mul,one_mul]

theorem rate_positive (p m f : F) (x : C) (hm : 𝟘 < m) (hf : 𝟘 < f) (hx : 𝟘 < D x) :
        𝟘 < read (S p m f) B x := by
    rw [read_B]
    exact TreeR.mul_pos (TreeR.mul_pos hm hf) hx

end CNNA.ClockAxis
