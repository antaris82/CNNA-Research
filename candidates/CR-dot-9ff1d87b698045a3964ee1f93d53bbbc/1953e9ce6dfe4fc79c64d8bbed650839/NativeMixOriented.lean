import NativeMixScaledOrbit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixOriented
open ConjugateCompiler NativeMixOrbit NativeMixScaledOrbit NativeMixTurn NativeMixBasis
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo

def sinFactor (beta : QStar) : QStar := (𝟙+𝟙)*(cosine0 beta*((𝟙+𝟙)*beta))

theorem sinFactor_lift (beta : QStar) : kk (ofQ beta) = ofQ (sinFactor beta) := by
    unfold kk k a sinFactor cosine0
    have ht : (t : F) = 𝟙+𝟙 := rfl
    rw [ht]
    simp only [ofQ_add,ofQ_mul,ofQ_neg,ofQ_one]

def backward (beta : QStar) : Bool := decide (sinFactor beta < 𝟘)
def sine (beta : QStar) (r : F) : F :=
    if backward beta then -(r*kk (ofQ beta)) else r*kk (ofQ beta)

theorem sine_nonneg (beta : QStar) (r : F) (hr : 𝟘 ≤ r) : 𝟘 ≤ sine beta r := by
    unfold sine backward
    rcases TOField.le_or_lt 𝟘 (sinFactor beta) with h | h
    · rw [decide_eq_false (TOField.not_lt_of_le h),ite_eq_right (by decide),sinFactor_lift]
      have h' := TreeR.mul_le_mul_of_nonneg_left hr (ofQ_le_ofQ h)
      rw [ofQ_zero,mul_zero] at h'
      exact h'
    · rw [decide_eq_true h,ite_eq_left rfl,sinFactor_lift,← mul_neg]
      have h' := TOField.neg_le_neg (TOField.le_of_lt h)
      rw [neg_zero] at h'
      rw [← ofQ_neg]
      have h'' := TreeR.mul_le_mul_of_nonneg_left hr (ofQ_le_ofQ h')
      rw [ofQ_zero,mul_zero] at h''
      exact h''

theorem sine_sq (beta : QStar) (r : F) (hr : r*r = mass (ofQ beta)) :
    sine beta r*sine beta r = ofQ (RationalQuarterCrossing.defect (cosine beta)) := by
    unfold sine
    cases backward beta
    · exact sine_square beta r hr
    · change (-(r*kk (ofQ beta)))*(-(r*kk (ofQ beta))) = _
      rw [neg_mul,mul_neg,neg_neg]
      exact sine_square beta r hr

theorem inv_mul (q w : r173RotationCoord) :
    r173RotationInv (r173RotationMul q w) =
      r173RotationMul (r173RotationInv q) (r173RotationInv w) := by
    apply Prod.ext
    · change q.1*w.1 + -(q.2*w.2) = q.1*w.1 + -((-q.2)*(-w.2))
      rw [neg_mul,mul_neg,neg_neg]
    · change -(q.2*w.1+q.1*w.2) = (-q.2)*w.1+q.1*(-w.2)
      rw [neg_add,neg_mul,mul_neg]

theorem inv_power (q : r173RotationCoord) (n : TreeN) :
    r173RotationInv (r240Powers q n) = r240Powers (r173RotationInv q) n := by
    induction n with
    | nil =>
      change r173RotationInv r173RotationOne = r173RotationOne
      unfold r173RotationInv r173RotationOne
      rw [neg_zero]
    | cons i n ih =>
      cases i
      change r173RotationInv (r173RotationMul q (r240Powers q n)) = r173RotationMul (r173RotationInv q) (r240Powers (r173RotationInv q) n)
      rw [inv_mul,ih]

def oriented (g h : Mark) (beta : QStar) (n : TreeN) : List Mark :=
    if backward beta then reversed g h n else repeats g h n

theorem oriented_scaled (p : N) (g h : Mark) (beta : QStar) (r : F) (w : r173RotationCoord)
    (he : B p (normal p g) (normal p h) = ofQ beta) (hr : r*r = mass (ofQ beta)) (n : TreeN) :
    program p (oriented g h beta n) (scaled p (normal p g) (normal p h) (ofQ beta) r w) =
      scaled p (normal p g) (normal p h) (ofQ beta) r
        (r173RotationMul (r240Powers (ofQ (cosine beta),sine beta r) n) w) := by
    unfold oriented sine
    have hp : phase (ofQ beta) r = (ofQ (cosine beta),r*kk (ofQ beta)) := by
      unfold phase
      rw [cosine_lift]
    cases backward beta
    · change program p (repeats g h n) _ = _
      rw [power_scaled p g h (ofQ beta) r w he hr n,hp]
      rfl
    · change program p (reversed g h n) _ = _
      rw [rev_scaled p g h (ofQ beta) r w he hr n,inv_power,hp]
      rfl

theorem oriented_lift (p : N) (g h : Mark) (beta : QStar) (r : F) (w : r173RotationCoord)
    (he : B p (normal p g) (normal p h) = ofQ beta) (hr : r*r = mass (ofQ beta)) (n : TreeN) :
    program p (oriented g h beta n) (scaled p (normal p g) (normal p h) (ofQ beta) r w) =
      scaled p (normal p g) (normal p h) (ofQ beta) r
        (r173RotationMul (RationalQuarterLift.lift (sine beta r)
          (RationalQuarterCrossing.orbit (cosine beta) n (𝟙,𝟘))) w) := by
    rw [oriented_scaled p g h beta r w he hr n,RationalQuarterLift.lift_orbit _ _ (sine_sq beta r hr)]
    rfl

end LocalStar.Rootless.NativeMixOriented
