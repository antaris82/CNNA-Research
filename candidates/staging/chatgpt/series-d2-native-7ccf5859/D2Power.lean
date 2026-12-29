import AngleLimit
import Phase3_0270.NativeEuler

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.SeriesD2Power

set_option maxHeartbeats 800000

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "X" => (PE.var o)
local notation "Y" => (PE.var (s o))
local notation "Z" => (PE.var (s (s o)))
local notation "V" => (PE.var (s (s (s o))))
local notation "e2" => (PE.one+PE.one)
local notation "two" => ((𝟙 : F)+𝟙)

def sq (x : F) : F := x*x

def second (f : TreeN → F) (n : TreeN) : F :=
    f (s (s n)) + f n + -(f (s n)+f (s n))

private theorem advance (x y z : F) (h : 𝟘 ≤ z+x + -(y+y)) (hxy : x ≤ y) : y ≤ z := by
    have hh := TreeR.add_le_add_right (y+y) h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
    have ht := TreeR.le_trans hh (TreeR.add_le_add_left z hxy)
    have hu := TreeR.add_le_add_right (-y) ht
    rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hu

theorem convex_bound (f : TreeN → F) (h₀ : 𝟘 ≤ f o) (h₁ : f o ≤ f (s o))
        (h : ∀ n, 𝟘 ≤ second f n) (n : TreeN) : 𝟘 ≤ f n := by
    suffices a : 𝟘 ≤ f n ∧ f n ≤ f (s n) from a.1
    induction n with
    | nil => exact ⟨h₀,h₁⟩
    | cons d n ih =>
        cases d
        exact ⟨TreeR.le_trans ih.1 ih.2,advance _ _ _ (h n) ih.2⟩

theorem ref_unit (v : C) (hv : G v) (n : TreeN) : G (ref v n) := by
    unfold ref r173RotationUnit
    rw [desired_norm r173RotationOne _ (fun _ => hv)]
    exact r173Rotation_one_unit

theorem chord_rec (v : C) (hv : G v) (n : TreeN) :
        second (fun j => chord (ref v j)) n =
          two*chord v + -(chord v * chord (ref v (s n))) := by
    unfold second
    dsimp only
    rw [chord_linear _ (ref_unit v hv (s (s n))),chord_linear _ (ref_unit v hv n),
        chord_linear _ (ref_unit v hv (s n)),chord_linear v hv]
    let t := ref v n
    let B := X*Z + -(Y*V)
    let A := X*B + -(Y*(Y*Z + X*V))
    let g (x : PE) := e2 + -(e2*x)
    have h : (two + -(two*(M v (M v t)).1)) + (two + -(two*t.1)) +
            -((two + -(two*(M v t).1))+(two + -(two*(M v t).1))) =
            two*(two + -(two*v.1)) + -((two + -(two*v.1))*(two + -(two*(M v t).1))) +
              two*(D v + -𝟙)*t.1 :=
        polyCheck_sound (lookup [v.1,v.2,t.1,t.2]) (show polyCheck
            (g A+g Z + -(g B+g B))
            (e2*g X + -(g X*g B) + e2*((X*X+Y*Y) + -PE.one)*Z) = true from by decide +kernel)
    rw [show D v = 𝟙 from hv,add_neg_cancel,mul_zero,zero_mul,add_zero] at h
    exact h

def raw (v : C) (n : TreeN) : F := sq (natR n) * chord v

def defect (v : C) (n : TreeN) : F := raw v n + -chord (ref v n)

theorem second_diff (f g : TreeN → F) (n : TreeN) :
        second (fun j => f j + -g j) n = second f n + -second g n := by
    let B := PE.var (s (s (s (s o))))
    let A := PE.var (s (s (s (s (s o)))))
    let dd (x y z : PE) := z+x + -(y+y)
    exact polyCheck_sound (lookup [f n,f (s n),f (s (s n)),g n,g (s n),g (s (s n))])
        (show polyCheck (dd (X + -V) (Y + -B) (Z + -A))
            (dd X Y Z + -dd V B A) = true from by decide +kernel)

theorem defect_step (v : C) (hv : G v) (n : TreeN) :
        second (defect v) n = chord v * chord (ref v (s n)) := by
    have hh : second (raw v) n = two*chord v := by
        unfold second raw sq
        rw [HeldBudget.count_succ (s n),HeldBudget.count_succ n]
        let B := PE.one + X
        let A := PE.one + B
        exact polyCheck_sound (lookup [natR n,chord v]) (show polyCheck
            (A*A*Y+X*X*Y + -(B*B*Y+B*B*Y)) (e2*Y) = true from by decide +kernel)
    change second (fun j => raw v j + -chord (ref v j)) n = _
    rw [second_diff (raw v) (fun j => chord (ref v j)),hh,chord_rec v hv,
        neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem raw_zero (v : C) : raw v o = 𝟘 := by
    unfold raw sq
    rw [show (natR o : F)=𝟘 from ofQ_zero,zero_mul,zero_mul]

theorem initial (v : C) : defect v o=𝟘 ∧ defect v (s o)=𝟘 := by
    have h : chord r173RotationOne = 𝟘 := by
        rw [chord_linear _ r173Rotation_one_unit]
        change two + -(two * 𝟙) = 𝟘
        rw [mul_one,add_neg_cancel]
    constructor
    · change raw v o + -chord r173RotationOne = 𝟘
      rw [raw_zero,h,neg_zero,zero_add]
    · unfold defect raw sq
      rw [ref_one,HeldBudget.count_succ,show (natR o : F)=𝟘 from ofQ_zero,
          add_zero,mul_one,one_mul,add_neg_cancel]

theorem defect_nn (v : C) (hv : G v) (n : TreeN) : 𝟘 ≤ defect v n := by
    apply convex_bound (defect v)
    · rw [(initial v).1]
      exact TreeR.le_refl _
    · rw [(initial v).1,(initial v).2]
      exact TreeR.le_refl _
    · intro k
      rw [defect_step v hv]
      exact c109_mul_nonneg (chord_nonneg _) (chord_nonneg _)

theorem raw_square (v : C) (n : TreeN) :
        second (fun j => sq (raw v j)) n =
            chord v * raw v (s n) + ((two*two*two + two + 𝟙)*(sq (natR (s n)))+two)*sq (chord v) := by
    unfold second raw sq
    dsimp only
    rw [HeldBudget.count_succ (s n),HeldBudget.count_succ n]
    let B := PE.one + X
    let A := PE.one + B
    let R (x : PE) := x*x*Y
    let H (x : PE) := R x*R x
    let J := (e2*e2*e2 + e2)+PE.one
    exact polyCheck_sound (lookup [natR n,chord v]) (show polyCheck
        (H A+H X + -(H B+H B)) (Y*R B+(J*(B*B)+e2)*(Y*Y)) = true from by decide +kernel)

theorem defect_upper (v : C) (hv : G v) (n : TreeN) :
        𝟘 ≤ sq (raw v n) + -defect v n := by
    have h₀ : sq (raw v o) + -defect v o = 𝟘 := by
        rw [raw_zero,(initial v).1,neg_zero,add_zero,sq,zero_mul]
    apply convex_bound (fun j => sq (raw v j) + -defect v j)
    · rw [h₀]
      exact TreeR.le_refl _
    · rw [h₀,(initial v).2,neg_zero,add_zero]
      exact c109_mul_self_nonneg _
    · intro k
      rw [second_diff (fun j => sq (raw v j)) (defect v),raw_square,defect_step v hv,
          add_comm (chord v * raw v (s k)),add_assoc,← mul_neg,← left_distrib]
      have h₁ : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
      have h₂ := c109_add_nonneg h₁ h₁
      have h₃ := c109_add_nonneg (c109_add_nonneg (c109_mul_nonneg
          (c109_mul_nonneg h₂ h₂) h₂) h₂) h₁
      exact c109_add_nonneg (c109_mul_nonneg
          (c109_add_nonneg (c109_mul_nonneg h₃ (c109_mul_self_nonneg _)) h₂)
          (c109_mul_self_nonneg _)) (c109_mul_nonneg (chord_nonneg v) (defect_nn v hv (s k)))

theorem power_bracket (v : C) (hv : G v) (n : TreeN) :
        chord (ref v n) ≤ raw v n ∧ raw v n ≤ chord (ref v n) + sq (raw v n) := by
    have h₁ := TreeR.add_le_add_right (chord (ref v n)) (defect_nn v hv n)
    have h₂ := TreeR.add_le_add_right (defect v n) (defect_upper v hv n)
    unfold defect at h₁
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h₁
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h₂
    unfold defect at h₂
    have h₃ := TreeR.add_le_add_right (chord (ref v n)) h₂
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (sq (raw v n))] at h₃
    exact ⟨h₁,h₃⟩

end CNNA.SeriesD2Power
