import ConstructiveCutEscape

open LocalStar LocalStar.Rootless

local notation "o" => (OmegaNode.spine TreeZ.zeroZ : OmegaNode TreeN.zero)
local notation "rB" => omegaUndirectedBackwardRay TreeN.zero o

example : cutRayEscapeBound rB [] = TreeN.zero := rfl
example : cutRayEscapeBound rB [o] = TreeN.one := rfl
example : cutRayEscapeBound rB [o, (rB).vertex TreeN.one] = TreeN.succ TreeN.two := rfl
example (r : OmegaUndirectedSimpleRay TreeN.zero) : OmegaUndirectedTailAdmissible r :=
  omegaUndirectedRay_admissible_constructive_zero r
