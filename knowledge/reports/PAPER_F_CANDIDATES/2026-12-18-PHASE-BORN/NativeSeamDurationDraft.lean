import NativeO6SeamResponseDraft
import NativeRotatingOutletDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFO6Seam CNNA.PaperFRotatingOutlet
namespace CNNA.PaperFSeamDuration

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ewBridgeOutletStep
local notation "U" => cl104U
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "P" => cl104Pow

theorem pos_cancel_zero (c x : F) (hc : 𝟘 < c) (he : c*x = 𝟘) : x = 𝟘 := by
    apply TreeR.le_antisymm
    · apply TreeR.le_of_not_lt
      intro hx
      have hh := TreeR.mul_pos hc hx
      rw [he] at hh
      exact TreeR.lt_irrefl _ hh
    · apply TreeR.le_of_not_lt
      intro hx
      have hh := TreeR.mul_lt_mul_of_pos_left hc hx
      rw [mul_zero,he] at hh
      exact TreeR.lt_irrefl _ hh

theorem beta_zero_iff (b : TreeN) (x : F) : q b*x = 𝟘 ↔ x = 𝟘 := by
    constructor
    · intro h
      apply pos_cancel_zero (q b*q b) x (beta_square_positive b)
      rw [mul_assoc,h,mul_zero]
    · intro h
      rw [h,mul_zero]

theorem survival_pos (b n : TreeN) : 𝟘 < P (a b) n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons h n ih =>
        cases h
        exact TreeR.mul_pos (native_outlet_amplitude_pos b) ih

theorem one_plus_pos (b : TreeN) : 𝟘 < 𝟙+a b :=
    c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) (native_outlet_amplitude_pos b)

theorem one_minus_pos (b : TreeN) : 𝟘 < 𝟙+ -a b := by
    apply c109_pos_of_mul_pos (one_plus_pos b)
    have h : (𝟙 + -a b)*(𝟙 + a b) = 𝟙 + -(a b*a b) := by
        rw [right_distrib,one_mul,neg_mul,left_distrib,mul_one,neg_add,← add_assoc,add_assoc 𝟙,
            add_neg_cancel,add_zero]
    rw [h]
    have hp := (native_outlet_survival_interval b).2
    rw [TreeR.lt_def,neg_zero,add_zero]
    exact hp

section Site
variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)

def run (b n : TreeN) (x y : F) := cl104Orbit p g k b n (pairStart p g x y)

def reserve (b n : TreeN) (x y : F) := B p (U p g k) (run p g k b n x y)

def emitted (b n : TreeN) (x y : F) := B p (X p g (s o)) (run p g k b n x y)

theorem run_succ (b n : TreeN) (x y : F) :
    run p g k b (s n) x y = T p g k b (run p g k b n x y) := rfl

include ho hi in
theorem inlet_pull (b n j : TreeN) (x y : F) :
    B p (Y p g j) (run p g k b (s n) x y) =
        B p (Y p g (s j)) (run p g k b n x y) := by
    rw [run_succ,← cl104_step_ws p g k hi b j,cl104_step_pair p g k ho]

include ho hi in
theorem inlet_empty (b n j : TreeN) (x y : F) :
    B p (Y p g j) (run p g k b (s n) x y) = 𝟘 := by
    induction n generalizing j with
    | nil =>
        rw [inlet_pull p g k ho hi]
        change B p (Y p g (s j)) (pairStart p g x y) = 𝟘
        rw [pairStart,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,cl104_gWWne p g (s j) o (TreeN.succ_ne_zero j),
            cl104_gWV,mul_zero,mul_zero,add_zero]
    | cons h n ih =>
        cases h
        rw [inlet_pull p g k ho hi]
        exact ih (s j)

include ho hi in
theorem seam_empty (b n : TreeN) (x y : F) :
    B p (X p g o) (run p g k b (s (s n)) x y) = 𝟘 := by
    rw [run_succ,← cl104_step_w0 p g k hi b,cl104_step_pair p g k ho,
        inlet_empty p g k ho hi]

include ho hi in
theorem step_after_two (b n : TreeN) (x y : F) :
    reserve p g k b (s (s (s n))) x y = a b*reserve p g k b (s (s n)) x y ∧
    emitted p g k b (s (s (s n))) x y = q b*reserve p g k b (s (s n)) x y :=
    bare_split p g k ho hi b _ (seam_empty p g k ho hi b n x y)

include ho hi in
theorem reserve_formula (b n : TreeN) (x y : F) :
    reserve p g k b (s (s n)) x y = P (a b) n * (-(q b*(x+a b*y))) := by
    induction n with
    | nil =>
        change bank p g k b (pairStart p g x y) = 𝟙 * _
        rw [second_bank p g k ho hi,one_mul,left_distrib (q b),neg_add,
            mul_comm x,neg_mul,mul_comm y,neg_mul,neg_mul,mul_assoc]
    | cons h n ih =>
        cases h
        change reserve p g k b (s (s (s n))) x y = _
        rw [(step_after_two p g k ho hi b n x y).1,ih,← mul_assoc]
        rfl

include ho hi in
theorem permanent_iff (b n : TreeN) (x y : F) :
    reserve p g k b (s (s n)) x y = 𝟘 ↔ x+a b*y = 𝟘 := by
    rw [reserve_formula p g k ho hi]
    constructor
    · intro h
      have hh := pos_cancel_zero _ _ (survival_pos b n) h
      apply (beta_zero_iff b _).mp
      have ht := congrArg (fun z : F => -z) hh
      rw [neg_neg,neg_zero] at ht
      exact ht
    · intro h
      rw [h,mul_zero,neg_zero,mul_zero]

include ho hi in
theorem fresh_zero_iff (b n : TreeN) (x y : F) :
    emitted p g k b (s (s (s n))) x y = 𝟘 ↔ x+a b*y = 𝟘 := by
    rw [(step_after_two p g k ho hi b n x y).2,beta_zero_iff,permanent_iff p g k ho hi]

include ho hi in
theorem out_sector_iff (b n : TreeN) (x y : F) :
    cl104Out p g k (run p g k b (s (s n)) x y) ↔ x+a b*y = 𝟘 := by
    constructor
    · intro h
      exact (permanent_iff p g k ho hi b n x y).mp h.1
    · intro h
      exact ⟨(permanent_iff p g k ho hi b n x y).mpr h,seam_empty p g k ho hi b n x y,
        fun j => inlet_empty p g k ho hi b (s n) j x y⟩

include ho hi in
theorem sign_control (b : TreeN) :
    let plus := a b
    let minus := -(a b)
    E p (pairStart p g minus 𝟙) = E p (pairStart p g plus 𝟙) ∧
    reserve p g k b (s o) minus 𝟙 = reserve p g k b (s o) plus 𝟙 ∧
    reserve p g k b (s o) minus 𝟙 ≠ 𝟘 ∧
    ∀ n : TreeN, cl104Out p g k (run p g k b (s (s n)) minus 𝟙) ∧
        emitted p g k b (s (s (s n))) minus 𝟙 = 𝟘 ∧
        emitted p g k b (s (s (s n))) plus 𝟙 ≠ 𝟘 := by
    dsimp only
    have d (x : F) : reserve p g k b (s o) x 𝟙 = -(q b) := by
        exact (first_bank p g k ho hi b x 𝟙).trans (one_mul _)
    rw [pair_energy,pair_energy,neg_mul_neg,d,d]
    refine ⟨rfl,rfl,?_,fun n => ?_⟩
    · intro h
      have hh := congrArg (fun z : F => -z) h
      rw [neg_neg,neg_zero] at hh
      exact cl104_beta_ne_zero b hh
    · rw [ne_eq,out_sector_iff p g k ho hi,fresh_zero_iff p g k ho hi,fresh_zero_iff p g k ho hi,
          mul_one,neg_add_cancel]
      have h := native_outlet_amplitude_pos b
      have hd := c109_pos_add (TreeR.le_of_lt h) h
      exact ⟨rfl,rfl,fun he => TreeR.lt_irrefl _ (he ▸ hd : (𝟘 : F) < 𝟘)⟩

include ho hi in
theorem equal_control (b n : TreeN) :
    emitted p g k b (s (s (s n))) 𝟙 𝟙 ≠ 𝟘 ∧
    emitted p g k b (s (s (s n))) 𝟙 (-𝟙) ≠ 𝟘 := by
    rw [ne_eq,ne_eq,fresh_zero_iff p g k ho hi,fresh_zero_iff p g k ho hi,mul_one,mul_neg,mul_one]
    constructor
    · intro h
      have hp := one_plus_pos b
      rw [h] at hp
      exact TreeR.lt_irrefl _ hp
    · intro h
      have hp := one_minus_pos b
      rw [h] at hp
      exact TreeR.lt_irrefl _ hp

include ho hi in
theorem first_two_pulses (b : TreeN) (x y : F) :
    emitted p g k b (s o) x y = y*a b ∧
    emitted p g k b (s (s o)) x y = x*a b + y*((-q b)*q b) := by
    have h12 := cl104_gVVne p g (s o) (s (s o)) (by intro h; cases h)
    have h10 := cl104_gVVne p g (s o) o (TreeN.succ_ne_zero _)
    change B p (X p g (s o)) (T p g k b (pairStart p g x y)) = _ ∧
        B p (X p g (s o)) (T p g k b (T p g k b (pairStart p g x y))) = _
    simp only [pairStart,cl104_step_add,cl104_step_scale,cl104_step_w0 p g k hi,
        cl104_step_v0 p g k ho hi,cl104_step_u p g k ho hi,cl104_step_vs p g k ho,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVU p g k ho,h12,h10,cl104_gVV,mul_zero,mul_one,zero_add,add_zero,and_self]

include ho hi in
theorem stop_pulses (b : TreeN) :
    emitted p g k b (s o) (-(a b)) 𝟙 = a b ∧
    emitted p g k b (s (s o)) (-(a b)) 𝟙 = -𝟙 := by
    rw [(first_two_pulses p g k ho hi b (-(a b)) 𝟙).1,
        (first_two_pulses p g k ho hi b (-(a b)) 𝟙).2,one_mul,one_mul,neg_mul,neg_mul,
        ← neg_add,add_comm (a b*a b),cl104_beta_sq]
    exact ⟨rfl,rfl⟩

end Site
end CNNA.PaperFSeamDuration
