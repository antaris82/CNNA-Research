import Phase3_0250.CL160NativeClosedReturn

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
namespace CNNA.ClosedReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def form (a q u r : F) := (𝟙+a)*(u*u) + a*q*(u*r) + a*(𝟙+a)*(r*r)

private def i := PE.var o
private def j := PE.var (s o)
private def x₀ := PE.var (s (s o))
private def y₀ := PE.var (s (s (s o)))
private def testForm (x y : PE) :=
    (PE.one+i)*(x*x) + i*j*(x*y) + i*(PE.one+i)*(y*y)
private def x₁ := i*(i*x₀ + -(j*y₀))
private def y₁ := j*x₀ + i*y₀
private def circle := j*j+i*i
private def err := (i*i+i+PE.one)*(x₀*x₀) + -(i*j*(x₀*y₀)) + i*(y₀*y₀)

private theorem update_cert :
    polyCheck (testForm x₁ y₁) (i*testForm x₀ y₀+i*(circle + -PE.one)*err) = true := by
    decide +kernel

theorem form_update (a q u r : F) (hr : q*q+a*a = 𝟙) :
    form a q (a*(a*u + -(q*r))) (q*u+a*r) = a*form a q u r := by
    have e := polyCheck_sound (lookup [a,q,u,r]) update_cert
    change form a q (a*(a*u + -(q*r))) (q*u+a*r) =
        a*form a q u r + a*(q*q+a*a + -𝟙)*((a*a+a+𝟙)*(u*u) + -(a*q*(u*r)) + a*(r*r)) at e
    rw [hr,add_neg_cancel,mul_zero,zero_mul,add_zero] at e
    exact e

private def slack := (x₀*x₀+x₀*x₀) + (i*i+i*i+i*i*i)*(y₀*y₀) + i*((x₀+j*y₀)*(x₀+j*y₀))

private theorem lower_cert :
    polyCheck (testForm x₀ y₀ + testForm x₀ y₀)
        (i*(x₀*x₀+y₀*y₀)+slack+i*(y₀*y₀)*(PE.one + -circle)) = true := by
    decide +kernel

theorem form_lower (a q u r : F) (ha : 𝟘 ≤ a) (hr : q*q+a*a = 𝟙) :
    a*(u*u+r*r) ≤ form a q u r + form a q u r := by
    have e := polyCheck_sound (lookup [a,q,u,r]) lower_cert
    let d := (u*u+u*u) + (a*a+a*a+a*a*a)*(r*r) + a*((u+q*r)*(u+q*r))
    change form a q u r + form a q u r = a*(u*u+r*r)+d+a*(r*r)*(𝟙 + -(q*q+a*a)) at e
    rw [hr,add_neg_cancel,mul_zero,add_zero] at e
    have aa := c109_mul_self_nonneg a
    have uu := c109_mul_self_nonneg u
    have hd : 𝟘 ≤ d := c109_add_nonneg
        (c109_add_nonneg (c109_add_nonneg uu uu)
            (c109_mul_nonneg (c109_add_nonneg (c109_add_nonneg aa aa) (c109_mul_nonneg aa ha))
                (c109_mul_self_nonneg r)))
        (c109_mul_nonneg ha (c109_mul_self_nonneg _))
    rw [e]
    have t := TreeR.add_le_add_left (a*(u*u+r*r)) hd
    rw [add_zero] at t
    exact t

variable (p : N) (c : Ports) (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "T" => round p c b

def gauge (z : V p) : F := form a q (bank p c z) (record p c z)

theorem gauge_step (z : V p) (hz : slot p c z = 𝟘) :
    gauge p c b (T z) = a*gauge p c b z := by
    obtain ⟨hr,_,hu⟩ := round_reads p c b z
    rw [hz,mul_zero,neg_zero,add_zero] at hu
    rw [gauge,gauge,hr,hu,drive,form_update _ _ _ _ (cl104_beta_sq b)]

theorem gauge_bound (z : V p) :
    a*activeEnergy p c z ≤ gauge p c b z + gauge p c b z :=
    form_lower a q _ _ (TreeR.le_of_lt (native_outlet_amplitude_pos b)) (cl104_beta_sq b)

theorem gauge_orbit (z : V p) (hz : clean p c z) (n : TreeN) :
    gauge p c b (UnaryPath.iterate T n z) = cl104Pow a n * gauge p c b z := by
    induction n with
    | nil => exact (one_mul _).symm
    | cons h n ih =>
        cases h
        change gauge p c b (T (UnaryPath.iterate T n z)) = cl104Pow a (s n) * _
        rw [gauge_step p c b _ (clean_orbit p c b z hz n).1,ih,cl104_pow_succ,mul_assoc]

theorem doubled_power (n : TreeN) :
    cl104Pow a (n+n) = cl104Pow (nativeOutletSurvival b) n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change cl104Pow a (s n+s n) = cl104Pow (a*a) (s n)
        rw [TreeN.succ_add,TreeN.add_succ,cl104_pow_succ,cl104_pow_succ,ih,cl104_pow_succ,mul_assoc,nativeOutletSurvival]

end CNNA.ClosedReturn
