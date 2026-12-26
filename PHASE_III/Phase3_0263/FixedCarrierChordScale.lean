import Phase3_0263.FixedCarrierClockLimit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FixedCarrierChordScale
open EdgeReturn StarCompression FixedEdgeMatrix FixedEdgePhaseLimit PolyId

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)
local notation "L" => TreeN.PathLE

theorem jump_calibration (p : N) (k m : TreeN) (i : J k) :
    sample p k m i TreeN.one = 𝟙 + jump p k m i (root p k i) := by
  unfold sample jump
  rw [EdgeReturn.unit]
  change signal p k i (block p k m (root p k i)) =
    𝟙 + (signal p k i (block p k m (root p k i)) + -𝟙)
  rw [← add_assoc,add_comm (𝟙 : F),add_assoc,add_neg_cancel,add_zero]

theorem mass_factor (k m : TreeN) :
    mass k = FixedEdgePhaseLimit.rho k * FixedEdgePhaseLimit.rho m * (𝟙 + -ofQ (gain k m)) := by
  rw [mul_assoc,rho_gain]
  unfold mass FixedEdgePhaseLimit.rho
  rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]

theorem chord_squared (p : N) (k m : TreeN) (i : J k) (hm : L k m) :
    r73HaarSqDist p (block p k m (root p k i)) (root p k i) =
      (t*t)*(t*t) * ((FixedEdgePhaseLimit.rho k*FixedEdgePhaseLimit.rho m) * (ofQ (gain k m)*(𝟙 + -ofQ (gain k m)))) := by
  rw [EdgeReturn.chord,jump_calibration,neg_add,← add_assoc,add_neg_cancel,zero_add,
    EdgeReturn.first_two p k m i hm,neg_neg,mass_factor k m]
  let g := PE.var o
  let a := PE.var TreeN.one
  let b := PE.var TreeN.two
  let u := PE.one + PE.one
  have h : polyCheck (u*(u*(u*(u*(g*(a*b*(PE.one + -g)))))))
      ((u*u)*(u*u)*((a*b)*(g*(PE.one + -g)))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (gain k m),FixedEdgePhaseLimit.rho k,FixedEdgePhaseLimit.rho m]) h

end LocalStar.Rootless.FixedCarrierChordScale
