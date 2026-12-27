import Phase3_0267.NormalizedReadout
import Phase3_0267.PairReadout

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

theorem archived_emissions_type (a b : R) :
    let c0 := ffDRPCalibratedMouth g f a b
    let t := ffDRPCalibratedTail g f a b
    let c1 := t[0]?.getD 𝟘
    let c2 := t[1]?.getD 𝟘
    let c3 := t[2]?.getD 𝟘
    let m1 := ffDRPNext g f c0 𝟘
    let m2 := ffDRPNext g f c1 m1
    let m3 := ffDRPNext g f c2 m2
    let d := normer g f
    let x := axisX g f a b
    let y := axisY g f a b
    ffDRPNext g f c3 m3 = 𝟘 ∧
    d*ffDRPEmit g f c0 𝟘 = c*c*x ∧ d*ffDRPEmit g f c1 m1 = c*c*y ∧
    d*ffDRPEmit g f c2 m2 = -x ∧ d*ffDRPEmit g f c3 m3 = -y := by
    exact emissions g f a b
#print axioms archived_emissions_type
end LocalStar.Rootless.PortBridge

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "two" => omegaRealTwo

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "T" => trace p g f

theorem archived_paired_writes_type (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let u := ffDRPCalibratedMouth g f a b
    let t := ffDRPCalibratedTail g f a b
    let v := t[0]?.getD 𝟘
    let w := t[1]?.getD 𝟘
    let z := t[2]?.getD 𝟘
    let m := ffDRPNext g f u 𝟘
    let n := ffDRPNext g f v m
    let r := ffDRPNext g f w n
    let e₀ := ffDRPEmit g f u 𝟘
    let e₁ := ffDRPEmit g f v m
    let e₂ := ffDRPEmit g f w n
    let e₃ := ffDRPEmit g f z r
    let A := fresh p g f a b false
    let B := fresh p g f a b true
    (two*A TreeN.two = e₀+e₁ ∧ two*B TreeN.two = e₁ + -e₀) ∧
    (two*A (s TreeN.two) = e₂+e₃ ∧ two*B (s TreeN.two) = e₃ + -e₂) := by
    exact paired_writes p g f h hf a b
#print axioms archived_paired_writes_type
end LocalStar.Rootless.PortBridge
