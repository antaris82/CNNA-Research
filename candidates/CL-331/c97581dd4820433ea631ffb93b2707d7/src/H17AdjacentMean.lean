import H17Settlement
import LagLimits

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag CNNA.PaperELagCoding
open LocalStar.Rootless.PortBridge

namespace CNNA.H17Statistics

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def lane (i : Bool) (n : TreeN) : F :=
    num (pulse (if i then counterWeight else weight) n)

def joint (i j : Bool) (n : TreeN) : F := lane i n * lane j (s n)

theorem complement (n : TreeN) : lane false n + lane true n = 𝟙 :=
    pulse_sum n

theorem lane_bdd (i : Bool) : Bdd (lane i) := by
    intro n
    rcases pulse_pair apparatus.out n with ⟨a,b⟩|⟨a,b⟩ <;>
        cases i <;> simp only [lane,Bool.false_eq_true,ite_false,ite_true,a,b,TreeR.natR_one,
            TreeR.natR_zero] <;>
        first | exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩ | exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩

theorem block_total (f : TreeN → F) (n : TreeN) : block f o n = total f n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change block f o n + f (o+n) = total f n + f n
        rw [ih,TreeN.zero_add]

theorem marginal_tiny (n : TreeN) : Tiny (total (lane false) n + -(num n*H)) (𝟙+𝟙) := by
    have hh := window_discrepancy apparatus.out o n
    rw [block_total] at hh
    have hc : total (centered weight) n = total (lane false) n + -(num n*H) := by
        change total (fun t => num (pulse weight t) + -H) n = _
        rw [total_add,total_const,mul_neg]
        rfl
    have hS : S+S = S*(𝟙+𝟙) := by rw [left_distrib,mul_one]
    rw [hc,hS] at hh
    let v := total (lane false) n + -(num n*H)
    have hs := r162SqrtSevenReal_pos
    have h₁ : v ≤ 𝟙+𝟙 := TreeR.le_of_not_lt (fun h => by
        have he := TreeR.mul_lt_mul_of_pos_left hs h
        exact TreeR.lt_irrefl _ (TreeR.lt_trans he hh.1))
    have h₂ : -v ≤ 𝟙+𝟙 := TreeR.le_of_not_lt (fun h => by
        have he := TreeR.mul_lt_mul_of_pos_left hs h
        rw [mul_neg] at he
        exact TreeR.lt_irrefl _ (TreeR.lt_trans he hh.2))
    exact ⟨by have h := TreeR.neg_le_neg h₂; rwa [neg_neg] at h,h₁⟩

theorem marginal_a : Mean (lane false) H := by
    intro e he
    refine ⟨𝟙+𝟙,fun n => (marginal_tiny n).widen ?_⟩
    have h := TreeR.add_le_add_left (𝟙+𝟙 : F) (num_times_nonneg n he)
    rwa [add_zero] at h

theorem marginal_b : Mean (lane true) H := by
    have h := (Mean.const 𝟙).plus marginal_a.negate
    have hh : (𝟙:F)+ -H = H := by rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero]
    rw [hh] at h
    apply h.congr
    intro n
    rw [← complement n,add_comm (lane false n),add_assoc,add_neg_cancel,add_zero]

theorem marginal (i : Bool) : Mean (lane i) H := by
    cases i
    · exact marginal_a
    · exact marginal_b

theorem shifted_marginal (i : Bool) : Mean (fun n => lane i (s n)) H := by
    apply (marginal i).replace
    intro n
    have h := boundary (lane_bdd i) u n
    change Tiny (total (fun j => lane i (s j)) n + -total (lane i) n) (num u)
    exact h

theorem ba_mean : Mean (joint true false) C1 := by
    exact mean_one.congr (fun n => by unfold event joint lane; rw [TreeN.add_one]; rfl)

theorem ab_identity (n : TreeN) :
    joint false true n = joint true false n+lane false n + -lane false (s n) := by
    unfold joint
    have hc := complement n
    have hs := complement (s n)
    have h1 : lane true n = 𝟙 + -lane false n := by rw [← hc,add_comm,← add_assoc,neg_add_cancel,zero_add]
    have h2 : lane true (s n) = 𝟙 + -lane false (s n) := by rw [← hs,add_comm,← add_assoc,neg_add_cancel,zero_add]
    rw [h1,h2]
    let X := PE.var o
    let Y := PE.var u
    exact polyCheck_sound (lookup [lane false n,lane false (s n)]) (show polyCheck
        (X*(PE.one+ -Y)) ((PE.one+ -X)*Y+X+ -Y) = true from by decide +kernel)

theorem ab_mean : Mean (joint false true) C1 := by
    have h := (ba_mean.plus marginal_a).plus (shifted_marginal false).negate
    rw [add_assoc,add_neg_cancel,add_zero] at h
    exact h.congr (fun n => (ab_identity n).symm)

theorem row_identity (i : Bool) (n : TreeN) :
    joint i false n + joint i true n = lane i n := by
    unfold joint
    rw [← left_distrib,complement,mul_one]

theorem aa_identity (n : TreeN) : joint false false n = lane false n+ -joint false true n := by
    rw [← row_identity false n,add_assoc,add_neg_cancel,add_zero]

theorem bb_identity (n : TreeN) : joint true true n = lane true n+ -joint true false n := by
    rw [← row_identity true n,add_comm (joint true false n),add_assoc,add_neg_cancel,add_zero]

theorem aa_mean : Mean (joint false false) (H+ -C1) :=
    (marginal_a.plus ab_mean.negate).congr (fun n => (aa_identity n).symm)

theorem bb_mean : Mean (joint true true) (H+ -C1) :=
    (marginal_b.plus ba_mean.negate).congr (fun n => (bb_identity n).symm)

def adjacentLaw (i j : Bool) : F := if i=j then H+ -C1 else C1

theorem joint_mean (i j : Bool) : Mean (joint i j) (adjacentLaw i j) := by
    cases i <;> cases j
    · exact aa_mean
    · exact ab_mean
    · exact ba_mean
    · exact bb_mean

theorem normalized : adjacentLaw false false + adjacentLaw false true +
    (adjacentLaw true false + adjacentLaw true true) = 𝟙 := by
    change (H+ -C1)+C1+(C1+(H+ -C1)) = 𝟙
    rw [add_assoc H,neg_add_cancel,add_zero,add_left_comm C1,add_neg_cancel,add_zero,c109_half_double]

theorem joint_limit (i j : Bool) : ConvergesTo (average (joint i j)) (adjacentLaw i j) :=
    (joint_mean i j).converges

end CNNA.H17Statistics
