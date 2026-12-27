import Phase3_0267.TraceCriterion

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless.PortBridge

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "two" => omegaRealTwo

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "d2" => (𝟙+(c*c)*(c*c))
local notation "G" => ffDRPRecordGain g f

def normer : R := r84C_sqrtR d2
def axisX (a b : R) : R := normer g f*(c*(a+b))
def axisY (a b : R) : R := normer g f*(c*(a + -b))

theorem normer_sq : normer g f*normer g f = d2 ∧ 𝟘 < d2 := by
    have le := TreeR.add_le_add_left (𝟙 : R) (omegaReal_square_nonneg (c*c))
    rw [add_zero] at le
    have hp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one le
    exact ⟨r84C_sqrtR_square _ (TreeR.le_of_lt hp),hp⟩

theorem normer_ne : normer g f ≠ 𝟘 := by
    intro he
    have hp := (normer_sq g f).2
    rw [← (normer_sq g f).1,he,zero_mul] at hp
    exact TreeR.lt_irrefl _ hp

theorem pulse_scaled (p : N) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let x := axisX g f a b
    let y := axisY g f a b
    let w := sine g f*sine g f
    let d := normer g f
    d*ffDRPCalibratedMouth g f a b = c*x ∧
    (ffDRPCalibratedTail g f a b).map (fun u => d*u) =
        [w*x+c*y,-(c*x)+w*y,-(c*y),𝟘] := by
    obtain ⟨e,z⟩ := pulse g f a b
    have hs : sine g f*sine g f = two*(two*mu g f) := by
        apply add_left_cancel (a := c*c)
        rw [unit g f p hf,circle]
    dsimp only [axisX,axisY]
    rw [e,z,hs]
    have dist (u v : R) : normer g f*(u*v) = u*(normer g f*v) := by
        rw [← mul_assoc,mul_comm (normer g f) u,mul_assoc]
    constructor
    · exact dist _ _
    · simp only [List.map_cons,List.map_nil,left_distrib (normer g f),mul_neg,mul_zero]
      rw [dist (two*(two*mu g f)),dist c (c*(a + -b)),dist c (c*(a+b)),
          dist (two*(two*mu g f))]

theorem emissions (a b : R) :
    let c0 := ffDRPCalibratedMouth g f a b
    let t := ffDRPCalibratedTail g f a b
    let c1 := (match t with | x :: _ => x | _ => 𝟘)
    let c2 := (match t with | _ :: x :: _ => x | _ => 𝟘)
    let c3 := (match t with | _ :: _ :: x :: _ => x | _ => 𝟘)
    let m1 := ffDRPNext g f c0 𝟘
    let m2 := ffDRPNext g f c1 m1
    let m3 := ffDRPNext g f c2 m2
    let d := normer g f
    let x := axisX g f a b
    let y := axisY g f a b
    ffDRPNext g f c3 m3 = 𝟘 ∧
    d*ffDRPEmit g f c0 𝟘 = c*c*x ∧ d*ffDRPEmit g f c1 m1 = c*c*y ∧
    d*ffDRPEmit g f c2 m2 = -x ∧ d*ffDRPEmit g f c3 m3 = -y := by
    obtain ⟨hz,h0,h1,h2,h3⟩ := ff_drp_calibrated_recurrence g f a b
    have first (u : R) : normer g f*(c*c*c*u) = c*c*(normer g f*(c*u)) := by
        rw [mul_assoc (c*c) c u,← mul_assoc (normer g f) (c*c),mul_comm (normer g f) (c*c),mul_assoc]
    have last (u : R) : normer g f*((-c)*u) = -(normer g f*(c*u)) := by rw [neg_mul,mul_neg]
    exact ⟨hz,(congrArg (fun z => normer g f*z) h0).trans (first _),
        (congrArg (fun z => normer g f*z) h1).trans (first _),
        (congrArg (fun z => normer g f*z) h2).trans (last _),
        (congrArg (fun z => normer g f*z) h3).trans (last _)⟩

private theorem factor (z u : R) :
    two*(G*(u*u)) = (normer g f*z)*(normer g f*z) ↔
    two*(G*(u*u)) = d2*(z*z) := by
    have e (w : R) : (w*z)*(w*z) = w*w*(z*z) := by
        rw [mul_assoc,← mul_assoc z w,mul_comm z w,mul_assoc w z,← mul_assoc]
    rw [e,(normer_sq g f).1]

theorem register_formula (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) (n : TreeN) :
    let x := axisX g f a b
    let y := axisY g f a b
    let e := ffDRPRecordE p g f a b n
    two*e false = (x+y)*(x+y) ∧ two*e true = (x + -y)*(x + -y) := by
    have he := ff_drp_source_calibrated_register_energy p g h f hf a b n
    change ffDRPRecordE p g f a b n false = G*(a*a) ∧ ffDRPRecordE p g f a b n true = G*(b*b) at he
    dsimp only [axisX,axisY]
    rw [he.1,he.2,← mul_neg,← left_distrib (normer g f),← left_distrib (normer g f)]
    let q := PE.var o
    let w := PE.var TreeN.one
    let v := PE.var TreeN.two
    let t := PE.one + PE.one
    let gain := q*q*t + (q*q*q)*(q*q*q)*t
    let z := PE.one + (q*q)*(q*q)
    let x := q*(w+v)
    let y := q*(w + -v)
    have h1 : polyCheck (t*(gain*(w*w))) (z*((x+y)*(x+y))) = true := by decide +kernel
    have h2 : polyCheck (t*(gain*(v*v))) (z*((x + -y)*(x + -y))) = true := by decide +kernel
    constructor
    · apply (factor g f _ _).mpr
      exact polyCheck_sound (ρ := lookup [c,a,b]) h1
    · apply (factor g f _ _).mpr
      exact polyCheck_sound (ρ := lookup [c,a,b]) h2

end LocalStar.Rootless.PortBridge
