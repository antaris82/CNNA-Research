import Long11Result

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

local notation "L" => TreeN.PathLE
local notation "SeqF" => TreeN → F
open LocalStar.Rootless.RegisterExistingComplex

def margins (l n : TreeN) := average armB n * average (fun i => armA (i+l)) n

theorem limitMargins (l : TreeN) : ConvergesTo (margins l) (H*H) :=
  TreeR.converges_mul (marginals l).1.converges (marginals l).2.converges

theorem cancelPrice {x y d : F} (h : x*d ≤ y*d) (hd : 𝟘 < d) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro t
  have v := TreeR.mul_lt_mul_of_pos_left hd t
  rw [mul_comm d y,mul_comm d x] at v
  exact TreeR.not_lt_of_le h v

theorem eventualSide {x a : SeqF} {v b : F} (hx : ConvergesTo x v)
    (hy : ConvergesTo a b) (h : v < b) :
    ∃ B, ∀ n, L B n → x n ≤ a n := by
  obtain ⟨B,hB⟩ := positive_eventually
    (TreeR.converges_add hy (TreeR.converges_neg hx)) (gap_pos h)
  refine ⟨B,fun n hn => ?_⟩
  have t := TreeR.add_le_add_right (x n) (TreeR.le_of_lt (hB n hn))
  rwa [zero_add,restore] at t

def LimitRatio (x y : SeqF) (w : F) : Prop :=
  ∀ ε : F, 𝟘 < ε → ∃ B, ∀ n, L B n →
    𝟘 < y n ∧ (∃ z, z * y n = x n) ∧
    ∀ z, z * y n = x n → (z ≤ w+ε ∧ w ≤ z+ε)

theorem quotient {x y : SeqF} {u v w : F} (hx : ConvergesTo x u)
    (hy : ConvergesTo y v) (hv : 𝟘 < v) (hw : v*w=u) : LimitRatio x y w := by
  intro ε he
  have l := TreeR.mul_pos hv he
  have le : u < v*(w+ε) := by rw [left_distrib,hw];exact above l
  have ri : v*(w + -ε) < u := by
    rw [left_distrib,hw,mul_neg]
    have q := TreeR.add_lt_add_right (-(v*ε)) l
    rw [zero_add,add_neg_cancel] at q
    have q' := left_lt u q
    rwa [add_zero] at q'
  obtain ⟨c,hc⟩ := positive_eventually hy hv
  obtain ⟨a,ha⟩ := eventualSide hx (TreeR.converges_mul hy (omegaRealConverges_constant _)) le
  obtain ⟨b,hb⟩ := eventualSide (TreeR.converges_mul hy (omegaRealConverges_constant _)) hx ri
  refine ⟨TreeN.maxN c (TreeN.maxN a b),fun n hn => ?_⟩
  have t := hc n (TreeN.le_of_maxN_le_left hn)
  have both := TreeN.le_of_maxN_le_right hn
  obtain ⟨z,hz⟩ := TreeR.exists_inv_of_apart (x:=y n) (Or.inr t)
  refine ⟨t,⟨x n*z,by rw [mul_assoc,mul_comm z,hz,mul_one]⟩,fun q hq => ?_⟩
  have lo := ha n (TreeN.le_of_maxN_le_left both)
  have hi := hb n (TreeN.le_of_maxN_le_right both)
  rw [← hq,mul_comm (y n)] at lo hi
  refine ⟨cancelPrice lo t,?_⟩
  have a' := TreeR.add_le_add_right ε (cancelPrice hi t)
  rwa [restore] at a'

theorem observed_ratio {l : TreeN} {v : F} (e : Mean (event l) v) :
    LimitRatio (average (event l)) (margins l) (ratio v) :=
  quotient e.converges (limitMargins l) (TreeR.mul_pos c109_half_pos c109_half_pos) (normalization v)

theorem empirical_limits :
    LimitRatio (average (event lag100)) (margins lag100) (ratio C100) ∧
    LimitRatio (average (event lag752)) (margins lag752) (ratio C752) :=
  ⟨observed_ratio mean100,observed_ratio mean752⟩

end CNNA.PaperELag.Long
