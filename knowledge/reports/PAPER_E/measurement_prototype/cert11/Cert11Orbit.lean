import Cert11Step
import Long11Defs

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELag CNNA.PaperECarry CNNA.PaperELagCoding CNNA.PaperEExact
namespace CNNA.PaperECert

local notation "F" => TreeR QStar
local notation "p" => D TreeN.one
local notation "realN" => (TreeR.natR : TreeN → F)

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Turn (d l h w : Signed) (n : TreeN) : Prop :=
  Bounds d l h (D n) ∧ realN n * p = D n + r w

theorem turn_one {d l h : Signed} (q : Bounds d l h p) : Turn d l h nil TreeN.one := by
  refine ⟨q,?_⟩
  rw [TreeR.natR_one,one_mul,r_zero,add_zero]

theorem turn_small {d l h w a b t : Signed} {m n : TreeN}
    (hd : 𝟘 < r d) (q : Turn d l h w m) (q' : Turn d a b t n)
    (u v z : Signed)
    (j : le d (inc h b) = false)
    (k : (le u (inc l a) && le (inc h b) v) = true)
    (f : (le z (inc w t) && le (inc w t) z) = true) : Turn d u v z (m+n) := by
  have bnd := sum_bounds q.1 q'.1
  have hl := bound_lt hd bnd (one_bounds d) j
  have e := d_add m n
  cases h₁ : carry m n with
  | false =>
    rw [h₁,bit_zero,add_zero] at e
    rw [e] at bnd
    refine ⟨widened bnd k,?_⟩
    rw [r_eq f,r_add,TreeR.natR_add,right_distrib,q.2,q'.2,add_add_add_comm,e]
  | true =>
    rw [h₁,bit_one] at e
    have low := TreeR.add_le_add_right 𝟙 (d_range (m+n)).1
    rw [zero_add,← e] at low
    exact False.elim (TreeR.not_lt_of_le low hl)

theorem turn_large {d l h w a b t : Signed} {m n : TreeN}
    (hd : 𝟘 < r d) (q : Turn d l h w m) (q' : Turn d a b t n)
    (u v z : Signed)
    (j : le (inc l a) d = false)
    (k : (le u (inc (inc l a) (opp d)) && le (inc (inc h b) (opp d)) v) = true)
    (f : (le z (inc unit (inc w t)) && le (inc unit (inc w t)) z) = true) :
    Turn d u v z (m+n) := by
  have bnd := sum_bounds q.1 q'.1
  have hl := bound_lt hd (one_bounds d) bnd j
  have e := d_add m n
  cases h₁ : carry m n with
  | false =>
    rw [h₁,bit_zero,add_zero] at e
    rw [e] at hl
    exact False.elim (TreeR.not_lt_of_le (d_range _).2 hl)
  | true =>
    rw [h₁,bit_one] at e
    have h' := sum_bounds bnd (reverse (one_bounds d))
    rw [e,add_assoc,add_neg_cancel,add_zero] at h'
    refine ⟨widened h' k,?_⟩
    rw [r_eq f,r_add,r_add,r_one,TreeR.natR_add,right_distrib,q.2,q'.2,add_add_add_comm,e,add_assoc]

theorem rescale {d l h : Signed} {x : F} (b : Bounds d l h x) :
    Bounds (inc d d) (inc l l) (inc h h) x := by
  rw [Bounds,r_add,r_add,r_add,right_distrib]
  exact ⟨TreeR.add_le_add b.1 b.1,TreeR.add_le_add b.2 b.2⟩

end CNNA.PaperECert
