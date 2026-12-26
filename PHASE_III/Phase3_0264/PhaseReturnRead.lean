import Phase3_0264.TailCoherence
import Phase3_0212.NativeRingCertificate
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn CNNA.TailLedger
open CNNA.PaperFO6Concurrent (Ports)

namespace CNNA.PhaseReturnRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar

variable (p : N) (c : Ports) (b : TreeN)

local notation "a" => cl104A b
local notation "q" => cl104Beta b

def reading (n : TreeN) (g l t : F) : F :=
    g * outputEnergy p c b (hidden p c t n) (s (s n)) + l

theorem read_exact (n : TreeN) (g l t : F) :
    reading p c b n g l t = g * (a * (𝟙 + -((q*q)*t))) * (a * (𝟙 + -((q*q)*t))) + l := by
    rw [reading,outputEnergy,load_contact, ← mul_assoc g]

private theorem three_scalar (g l aa r : F) :
    let x := g*(aa*(𝟙+r))*(aa*(𝟙+r))+l
    let y := g*(aa*(𝟙+ -r))*(aa*(𝟙+ -r))+l
    let z := g*aa*aa+l
    ((x+y)+ -(z+z))+((x+y)+ -(z+z)) = r*(x+ -y) := by
    let G := PE.var o
    let L := PE.var (s o)
    let A := PE.var (s (s o))
    let R := PE.var (s (s (s o)))
    let X := G*(A*(PE.one+R))*(A*(PE.one+R))+L
    let Y := G*(A*(PE.one+ -R))*(A*(PE.one+ -R))+L
    let Z := G*A*A+L
    exact fast_sound (lookup [g,l,aa,r]) (show fastCheck
        (((X+Y)+ -(Z+Z))+((X+Y)+ -(Z+Z))) (R*(X+ -Y)) = true from by decide +kernel)

theorem phase_ratio (n : TreeN) (g l t : F) :
    let x := reading p c b n g l (-t)
    let y := reading p c b n g l t
    let z := reading p c b n g l 𝟘
    ((x+y)+ -(z+z))+((x+y)+ -(z+z)) = ((q*q)*t)*(x+ -y) := by
    dsimp only
    simp only [read_exact,mul_neg,neg_neg,mul_zero,neg_zero,add_zero,mul_one]
    exact three_scalar g l a ((q*q)*t)

private theorem contrast_scalar (g l aa r : F) :
    let x := g*(aa*(𝟙+r))*(aa*(𝟙+r))+l
    let y := g*(aa*(𝟙+ -r))*(aa*(𝟙+ -r))+l
    x+ -y = (g*aa*aa)*((r+r)+(r+r)) := by
    let G := PE.var o
    let L := PE.var (s o)
    let A := PE.var (s (s o))
    let R := PE.var (s (s (s o)))
    let X := G*(A*(PE.one+R))*(A*(PE.one+R))+L
    let Y := G*(A*(PE.one+ -R))*(A*(PE.one+ -R))+L
    exact fast_sound (lookup [g,l,aa,r]) (show fastCheck
        (X+ -Y) ((G*A*A)*((R+R)+(R+R))) = true from by decide +kernel)

theorem contrast_exact (n : TreeN) (g l t : F) :
    let r := (q*q)*t
    reading p c b n g l (-t) + -reading p c b n g l t =
        (g*a*a)*((r+r)+(r+r)) := by
    dsimp only
    simp only [read_exact,mul_neg,neg_neg]
    exact contrast_scalar g l a ((q*q)*t)

theorem phase_unique (n : TreeN) (g l t u : F) :
    let x := reading p c b n g l (-t)
    let y := reading p c b n g l t
    let z := reading p c b n g l 𝟘
    x+ -y ≠ 𝟘 →
        ((x+y)+ -(z+z))+((x+y)+ -(z+z)) = u*(x+ -y) →
        u = (q*q)*t := by
    dsimp only
    intro hd hu
    have hh := hu.symm.trans (phase_ratio p c b n g l t)
    rw [mul_comm u, mul_comm ((q*q)*t)] at hh
    exact TreeR.mul_left_cancel_of_ne hd hh

end CNNA.PhaseReturnRead
