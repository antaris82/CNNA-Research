import Source
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_unit)
namespace CNNA.QuantumCheck
open CNNA.Source
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
variable (p : N) (d : Pair) (k : F)

theorem sq (x : F) : 𝟘 ≤ x*x := omegaReal_square_nonneg x

/-- The two path energies add up to the source energy. -/
theorem shares (t : F) : ray k t false * ray k t false + ray k t true * ray k t true = t*t := by
  have e : r173RotationNorm (turn k) = 𝟙 := turn_unit k
  unfold r173RotationNorm at e
  simp only [ray]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (turn k).2,← right_distrib,e,one_mul]

theorem shares' (t : F) (a : Bool) :
    ray k t a * ray k t a + ray k t (!a) * ray k t (!a) = t*t := by
  cases a
  · exact shares k t
  · exact (add_comm _ _).trans (shares k t)

/-- Energy taken up by the material mode at the capture counted by a detection. -/
def uptake (u v t : F) (n : TreeN) (a : Bool) : F :=
  val p (a,atom) o (tick p d k (run p d k (pulse p u v t) n)) *
  val p (a,atom) o (tick p d k (run p d k (pulse p u v t) n))

/-- A detection never takes up more energy than its own path carries. -/
theorem localBound {u v t : F} {a : Bool} {n : TreeN}
    (h : Detection p d k (run p d k (pulse p u v t) n) a) :
    uptake p d k u v t n a ≤ ray k t a * ray k t a := by
  have e := onlyTime p d k h
  have f := (window p d k u v t a).1
  rw [← e] at f
  have g := h.2.2.1
  rw [f] at g
  rw [← g]
  have q := TreeR.add_le_add_right (uptake p d k u v t n a)
    (sq (val p (a,heat) o (tick p d k (run p d k (pulse p u v t) n))))
  rw [zero_add] at q
  exact q

/-- If one detection takes up the whole source energy, the other path was empty. -/
theorem wholeQuantum {u v t : F} {a : Bool} {n : TreeN}
    (h : Detection p d k (run p d k (pulse p u v t) n) a)
    (full : uptake p d k u v t n a = t*t) : ray k t (!a) = 𝟘 := by
  have e := localBound p d k h
  rw [full,← shares' k t a] at e
  have f := TreeR.add_le_add_left (-(ray k t a * ray k t a)) e
  rw [← add_assoc,add_comm (-(ray k t a * ray k t a)),add_neg_cancel,zero_add] at f
  exact (omegaReal_square_eq_zero_iff _).1 (TreeR.le_antisymm f (sq _))

/-- If a detection needs more than half of the source energy, at most one site detects. -/
theorem atMostOne {u v t e : F} (half : t*t < e+e) {n m : TreeN}
    (h : Detection p d k (run p d k (pulse p u v t) n) false)
    (g : Detection p d k (run p d k (pulse p u v t) m) true)
    (eh : e ≤ uptake p d k u v t n false) (eg : e ≤ uptake p d k u v t m true) : False := by
  have q := TreeR.add_le_add (TreeR.le_trans eh (localBound p d k h))
    (TreeR.le_trans eg (localBound p d k g))
  rw [shares] at q
  exact TreeR.not_lt_of_le q half

/-- With equal paths and the same requirement, no site detects. -/
theorem evenNone {u v t e : F} (half : t*t < e+e)
    (even : ray k t false * ray k t false = ray k t true * ray k t true)
    {a : Bool} {n : TreeN} (h : Detection p d k (run p d k (pulse p u v t) n) a)
    (eh : e ≤ uptake p d k u v t n a) : False := by
  have q := TreeR.le_trans eh (localBound p d k h)
  have r : ray k t a * ray k t a + ray k t a * ray k t a = t*t := by
    have w := shares k t
    cases a
    · rw [← even] at w; exact w
    · rw [even] at w; exact w
  have z := TreeR.add_le_add q q
  rw [r] at z
  exact TreeR.not_lt_of_le z half
end CNNA.QuantumCheck
