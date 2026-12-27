import Phase3_0267.ConcreteRun

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "U" => ffDRPProtectedRound p g f
local notation "C" => ffDRPState p g f
local notation "M" => ffDRPNext g f
local notation "E" => ffDRPEmit g f
local notation "B" => ffDRPBank p g o
local notation "W" => ffDRPStored p g
local notation "A" => omegaHaarCompletion_add p

theorem stages (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let m := ffDRPCalibratedMouth g f a b
    let l := ffDRPCalibratedTail g f a b
    let u := (match l with | x :: _ => x | _ => 𝟘)
    let v := (match l with | _ :: x :: _ => x | _ => 𝟘)
    let w := (match l with | _ :: _ :: x :: _ => x | _ => 𝟘)
    let t := M u (M m 𝟘)
    let e := E m 𝟘
    let d := E u (M m 𝟘)
    let x := E v t
    let y := E w (M v t)
    let r := run p g f a b
    r TreeN.one = C m 𝟘 [u,v,w,𝟘] [] ∧
    r TreeN.two = C v t [w,𝟘] [d,e] ∧
    r (s TreeN.two) = A (B [y,x]) (W (ffDRPBurstPlus d e) (ffDRPBurstMinus d e) TreeN.two) := by
    intro m l u v w t e d x y r
    have first : r TreeN.one = C m 𝟘 [u,v,w,𝟘] [] :=
        ff_drp_source_enters_mouth p g h f hf m [u,v,w,𝟘]
    have second : r TreeN.two = C v t [w,𝟘] [d,e] := by
        change U (r TreeN.one) = _
        rw [first]
        have b0 : C m 𝟘 [u,v,w,𝟘] [] = C m 𝟘 [u,v,w,𝟘] [𝟘+𝟘,𝟘 + -𝟘] := by
            simp only [zero_add,neg_zero,ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,
                omegaHaarCompletion_zero_add]
        rw [b0,ff_drp_protected_driven_block p g h f hf]
        simp only [ffDRPStored,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
        rfl
    refine ⟨first,second,?_⟩
    change U (r TreeN.two) = _
    rw [second]
    obtain ⟨hl,hr⟩ := ff_drp_burst_stereo_split d e
    have z : M w (M v t) = 𝟘 := (ff_drp_calibrated_recurrence g f a b).1
    have k := ff_drp_protected_driven_block p g h f hf v t w 𝟘
        (ffDRPBurstPlus d e) (ffDRPBurstMinus d e) []
    dsimp only at k
    rw [hl,hr,z] at k
    have empty : C 𝟘 𝟘 [] [y,x] = B [y,x] := by
        simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    rw [← empty]
    exact k

open LocalStar.PolyId
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem local_balance (a t : R) :
    square (E a t) + mu g f * square (M a t) = square a + mu g f * square t := by
    let x := PE.var o
    let y := PE.var TreeN.one
    let z := PE.var TreeN.two
    let k := PE.one + PE.one
    let w := k*x + -PE.one
    let r := (PE.one + -x)*x
    let v := y*w+z*(k*r)
    let b := y*(-k)+z*w
    have e : polyCheck (v*v+r*(b*b)) (y*y+r*(z*z)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ffRecordAngle g f,a,t]) e

end LocalStar.Rootless.PortBridge
