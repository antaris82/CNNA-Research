import ProductInverse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.MomentTail

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

private theorem add_bound {a b c d : F} (h : a≤b) (k : c≤d) : a+c≤b+d :=
    TreeR.le_trans (TreeR.add_le_add_right c h) (TreeR.add_le_add_left b k)

private theorem mul_bound {a b q : F} (h : a≤b) (hq : 𝟘≤q) : a*q≤b*q := by
    have e := TreeR.mul_le_mul_of_nonneg_left hq h
    rw [mul_comm q a,mul_comm q b] at e
    exact e

structure Sample where
    time : F
    weight : F
    timeCap : F
    weightCap : F
    nonneg : 𝟘≤weight
    timeUpper : time≤timeCap
    timeLower : -time≤timeCap
    wtUpper : weight≤weightCap
    capNonneg : 𝟘≤timeCap

def mass : List Sample → F
    | [] => 𝟘
    | x::xs => x.weight+mass xs

def massCap : List Sample → F
    | [] => 𝟘
    | x::xs => x.weightCap+massCap xs

def moment : List Sample → F
    | [] => 𝟘
    | x::xs => x.time*x.weight+moment xs

def momentCap : List Sample → F
    | [] => 𝟘
    | x::xs => x.timeCap*x.weightCap+momentCap xs

theorem term_upper (x : Sample) : x.time*x.weight≤x.timeCap*x.weightCap :=
    TreeR.le_trans (mul_bound x.timeUpper x.nonneg)
      (TreeR.mul_le_mul_of_nonneg_left x.capNonneg x.wtUpper)

theorem term_lower (x : Sample) : -(x.time*x.weight)≤x.timeCap*x.weightCap := by
    rw [← neg_mul]
    exact TreeR.le_trans (mul_bound x.timeLower x.nonneg)
      (TreeR.mul_le_mul_of_nonneg_left x.capNonneg x.wtUpper)

theorem mass_bound (L : List Sample) : mass L≤massCap L := by
    induction L with
    | nil => exact TreeR.le_refl _
    | cons x xs ih => exact add_bound x.wtUpper ih

theorem mass_nonneg (L : List Sample) : 𝟘≤mass L := by
    induction L with
    | nil => exact TreeR.le_refl _
    | cons x xs ih =>
      have h := add_bound x.nonneg ih
      rw [zero_add] at h
      exact h

theorem moment_upper (L : List Sample) : moment L≤momentCap L := by
    induction L with
    | nil => exact TreeR.le_refl _
    | cons x xs ih => exact add_bound (term_upper x) ih

theorem moment_lower (L : List Sample) : -moment L≤momentCap L := by
    induction L with
    | nil =>
      change -(𝟘 : F)≤𝟘
      rw [neg_zero]
      exact TreeR.le_refl _
    | cons x xs ih =>
      rw [moment,neg_add]
      exact add_bound (term_lower x) ih

theorem mass_append (L K : List Sample) : mass (L++K)=mass L+mass K := by
    induction L with
    | nil => rw [List.nil_append,mass,zero_add]
    | cons x xs ih => rw [List.cons_append,mass,mass,ih,add_assoc]

theorem moment_append (L K : List Sample) : moment (L++K)=moment L+moment K := by
    induction L with
    | nil => rw [List.nil_append,moment,zero_add]
    | cons x xs ih => rw [List.cons_append,moment,moment,ih,add_assoc]

theorem cross_identity (a b m r : F) :
        (a+b)*m + -(a*(m+r)) = b*m + -(a*r) := by
    rw [right_distrib,left_distrib,neg_add,add_add_add_comm,add_neg_cancel,zero_add]

theorem centered_tail (L K : List Sample) :
        moment (L++K)*mass L + -(moment L*mass (L++K)) ≤
          momentCap K*mass L+momentCap L*massCap K ∧
        -(moment (L++K)*mass L + -(moment L*mass (L++K))) ≤
          momentCap K*mass L+momentCap L*massCap K := by
    have hc : 𝟘≤momentCap L := by
      induction L with
      | nil => exact TreeR.le_refl _
      | cons x xs ih =>
        have hw := TreeR.le_trans x.nonneg x.wtUpper
        have ht := TreeR.mul_le_mul_of_nonneg_left x.capNonneg hw
        rw [mul_zero] at ht
        have he := add_bound ht ih
        rw [zero_add] at he
        exact he
    rw [moment_append,mass_append,cross_identity]
    constructor
    · rw [← neg_mul]
      exact add_bound (mul_bound (moment_upper K) (mass_nonneg L))
        (TreeR.le_trans (mul_bound (moment_lower L) (mass_nonneg K))
          (TreeR.mul_le_mul_of_nonneg_left hc (mass_bound K)))
    · rw [neg_add,neg_neg,← neg_mul]
      exact add_bound (mul_bound (moment_lower K) (mass_nonneg L))
        (TreeR.le_trans (mul_bound (moment_upper L) (mass_nonneg K))
          (TreeR.mul_le_mul_of_nonneg_left hc (mass_bound K)))

end CNNA.MomentTail
