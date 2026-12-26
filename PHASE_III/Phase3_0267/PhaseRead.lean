import Phase3_0267.Realization
import Phase3_0267.PacketTime

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "u" => TreeN.one
local notation "G" => ffDRPRecordGain apparatus u
local notation "M" => r173RotationMul

def lobe (k : TreeN) := (z k).1 + (z k).2
def otherLobe (k : TreeN) := (z k).1 + -(z k).2

def contrast (p : N) (k n : TreeN) :=
  let f := ffDRPRecordE p apparatus u (lobe k) (otherLobe k) n
  f false + -f true

def clockRead (p : N) (k n : TreeN) :=
  CNNA.ModeClock.total CNNA.ModeClock.compareRate
    (PacketTime.rows p apparatus u (lobe k) (otherLobe k) n)

theorem orbit_add (k t : TreeN) : z (k+t) = M (z k) (z t) := by
  induction k with
  | nil =>
    have h : z o = r173RotationOne := phase_power apparatus.out o
    change z t = M (z o) (z t)
    rw [h,r173Rotation_mul_comm,r173Rotation_mul_one]
  | cons d k ih =>
    cases d
    change z (s (k+t)) = M (z (s k)) (z t)
    rw [advance apparatus.out,advance apparatus.out k,ih,r173Rotation_mul_assoc]

theorem clock_quadratures (p : N) (k n : TreeN) :
    contrast p k n = (G+G)*(z (k+k)).2 ∧ clockRead p k n = -(G*(z (k+k)).1) := by
  have he := ff_drp_source_calibrated_register_energy p apparatus rfl u (TreeN.zero_le u)
    (lobe k) (otherLobe k) n
  have hs := PacketTime.signed_rate p apparatus u rfl (TreeN.zero_le u) (lobe k) (otherLobe k) n
  let x := (z k).1
  let y := (z k).2
  let X := PE.var o
  let Y := PE.var (s o)
  let a := X+Y
  let b := X+ -Y
  have hd : lobe k*lobe k + -(otherLobe k*otherLobe k) = (y*x+x*y)+(y*x+x*y) :=
    polyCheck_sound (lookup [x,y]) (show polyCheck (a*a + -(b*b)) ((Y*X+X*Y)+(Y*X+X*Y)) = true
      from by decide +kernel)
  have hc : lobe k*otherLobe k = x*x + -(y*y) :=
    polyCheck_sound (lookup [x,y]) (show polyCheck (a*b) (X*X + -(Y*Y)) = true from by decide +kernel)
  rw [orbit_add]
  constructor
  · let f := ffDRPRecordE p apparatus u (lobe k) (otherLobe k) n
    change f false = G*(lobe k*lobe k) ∧ f true = G*(otherLobe k*otherLobe k) at he
    change f false + -f true = (G+G)*(y*x+x*y)
    rw [he.1,he.2,← mul_neg,← left_distrib,hd,left_distrib,right_distrib]
  · change clockRead p k n = -(G*(lobe k*otherLobe k)) at hs
    rw [hs,hc]
    rfl

theorem two_times (p : N) (k t n m : TreeN) :
    contrast p (k+t) m = (z (t+t)).1 * contrast p k n +
      ((z (t+t)).2 + (z (t+t)).2) * -clockRead p k n := by
  rw [(clock_quadratures p (k+t) m).1,(clock_quadratures p k n).1,
    (clock_quadratures p k n).2,neg_neg]
  have hi : k+t+(k+t) = k+k+(t+t) := by
    rw [TreeN.add_assoc,← TreeN.add_assoc t k t,TreeN.add_comm t k,
      TreeN.add_assoc k t t,← TreeN.add_assoc]
  rw [hi,orbit_add (k+k) (t+t)]
  let a := z (k+k)
  let b := z (t+t)
  change (G+G)*(a.2*b.1+a.1*b.2) = b.1*((G+G)*a.2) + (b.2+b.2)*(G*a.1)
  rw [left_distrib,mul_comm a.2 b.1,mul_left_comm (G+G) b.1,right_distrib G G (a.1*b.2),
    right_distrib b.2,mul_comm a.1 b.2,mul_left_comm G b.2 a.1]

theorem observable_lag (t : TreeN) :
    (z (s t + s t)).2 + (z (s t + s t)).2 ≠ 𝟘 := by
  have hn : (z (s t + s t)).2 ≠ 𝟘 := by
    change ofQ (phaseOrbit (s (t+s t))).2 * r162SqrtSevenReal ≠ 𝟘
    apply TreeR.mul_ne_zero'
    · intro h
      rw [← ofQ_zero] at h
      exact second_ne apparatus.out (t+s t) (ofQ_injective h)
    · intro h
      have hh := r162SqrtSevenReal_pos
      rw [h] at hh
      exact TreeR.lt_irrefl _ hh
  intro h
  have hx := congrArg (fun x : F => x*c109Half) h
  change (_+_)*c109Half = 𝟘*c109Half at hx
  rw [right_distrib,← left_distrib,c109_half_double,mul_one,zero_mul] at hx
  exact hn hx

theorem two_time_recovery (p : N) (k t n m : TreeN) (q : F) :
    contrast p (k+s t) m = (z (s t+s t)).1 * contrast p k n +
      ((z (s t+s t)).2 + (z (s t+s t)).2) * -q ↔ q = clockRead p k n := by
  rw [two_times p k (s t) n m]
  constructor
  · intro h
    have hh := TreeR.mul_left_cancel_of_ne (observable_lag t) (add_left_cancel h)
    have ht := congrArg Neg.neg hh
    rw [neg_neg,neg_neg] at ht
    exact ht.symm
  · intro h
    rw [h]

end CNNA.PaperETemporal
