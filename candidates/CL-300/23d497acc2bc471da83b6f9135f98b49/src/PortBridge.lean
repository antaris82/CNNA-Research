import Phase3_0189.GenesisDRPExclusiveRecord

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless.PortBridge

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "two" => omegaRealTwo

variable (g : FFLateralSite) (f : TreeN)

local notation "c" => ffRecordSelfAmplitude g f
local notation "l" => ffRecordAngle g f

def mu : R := (𝟙 + -l)*l
def radius : R := r84C_sqrtR (mu g f)
def sine : R := two * radius g f

theorem radius_sq (p : N) (hf : TreeN.PathLE g.arity f) :
    radius g f * radius g f = mu g f := by
    apply r84C_sqrtR_square
    unfold mu
    rw [← ff_record_foreign_transverse_energy p g f hf]
    exact omegaHaarCompletion_energy_nonneg p _

theorem circle : c*c + two*(two * mu g f) = 𝟙 := by
    let x := PE.var o
    let d := PE.one + PE.one
    let k := d*x + -PE.one
    have hc : polyCheck (k*k+d*(d*((PE.one + -x)*x))) PE.one = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [l]) hc

theorem unit (p : N) (hf : TreeN.PathLE g.arity f) :
    c*c + sine g f * sine g f = 𝟙 := by
    unfold sine
    rw [mul_assoc, ← mul_assoc (radius g f) two, mul_comm (radius g f) two,
        mul_assoc two (radius g f), radius_sq g f p hf, circle]

theorem rotation (p : N) (hf : TreeN.PathLE g.arity f) (u t : R) :
    ffDRPEmit g f u t = c*u + sine g f*(radius g f*t) ∧
    radius g f*ffDRPNext g f u t = -(sine g f*u) + c*(radius g f*t) := by
    constructor
    · change u*c + t*(two*mu g f) = _
      rw [sine,← mul_assoc (two * radius g f),mul_assoc two (radius g f),
          radius_sq g f p hf,mul_comm u c,mul_comm t]
    · rw [ffDRPNext,left_distrib,mul_neg,mul_neg,← mul_assoc (radius g f) u,
          mul_comm (radius g f*u) two,← mul_assoc two (radius g f),
          ← mul_assoc (radius g f) t,mul_comm (radius g f*t) c]
      rfl

def memory (u : TreeN → R) : TreeN → R
    | [] => 𝟘
    | _ :: k => ffDRPNext g f (u k) (memory u k)

def weightedPast (u : TreeN → R) : TreeN → R
    | [] => 𝟘
    | _ :: k => u k + c * weightedPast u k

theorem eliminated (u : TreeN → R) (n : TreeN) :
    memory g f u n = -(two * weightedPast g f u n) := by
    induction n with
    | nil => rw [memory,weightedPast,mul_zero,neg_zero]
    | cons i k ih =>
        rw [memory,ffDRPNext,ih,weightedPast,left_distrib,neg_add,mul_neg,neg_mul,
            mul_comm (u k) two,mul_comm (two * weightedPast g f u k) c,
            ← mul_assoc c two,mul_comm c two,mul_assoc]

theorem history (p : N) (hf : TreeN.PathLE g.arity f) (u : TreeN → R) (n : TreeN) :
    ffDRPEmit g f (u n) (memory g f u n) =
        c*u n + -(sine g f*sine g f*weightedPast g f u n) := by
    rw [(rotation g f p hf _ _).1,eliminated,mul_neg,mul_neg,
        ← mul_assoc (radius g f) two,mul_comm (radius g f) two,
        ← mul_assoc (sine g f)]
    rfl

theorem pulse (a b : R) :
    let x := c*(a+b)
    let y := c*(a + -b)
    let h := two*(two*mu g f)
    ffDRPCalibratedMouth g f a b = c*x ∧
    ffDRPCalibratedTail g f a b = [h*x + c*y,-(c*x) + h*y,-(c*y),𝟘] := by
    dsimp only
    constructor
    · exact mul_assoc c c (a+b)
    · unfold ffDRPCalibratedTail ffDRPBackMouth ffDRPBackMemory
      let q := PE.var o
      let x := PE.var TreeN.one
      let y := PE.var TreeN.two
      let d := PE.one + PE.one
      let k := d*q + -PE.one
      let z := d*((PE.one + -q)*q)
      let h := d*z
      let v := k*(x+y)
      let w := k*(x + -y)
      let e := k*k*k*(x + -y)
      let i := (-k)*(x+y)
      let j := (-k)*(x + -y)
      let t := j*d + PE.zero*k
      have h1 : polyCheck (e*k + (i*d + t*k)*(-z)) (h*v + k*w) = true := by decide +kernel
      have h2 : polyCheck (i*k + t*(-z)) (-(k*v) + h*w) = true := by decide +kernel
      have h3 : polyCheck (j*k + PE.zero*(-z)) (-(k*w)) = true := by decide +kernel
      refine congr (congrArg List.cons ?_) (congr (congrArg List.cons ?_) (congr (congrArg List.cons ?_) rfl))
      · exact polyCheck_sound (ρ := lookup [l,a,b]) h1
      · exact polyCheck_sound (ρ := lookup [l,a,b]) h2
      · exact polyCheck_sound (ρ := lookup [l,a,b]) h3

end LocalStar.Rootless.PortBridge
