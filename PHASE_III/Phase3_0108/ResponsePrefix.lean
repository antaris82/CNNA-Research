import Rootless_Global.G696HaarCriticalGreenResistance
open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy PolyId
private theorem collective_prefix_cert :
    polyCheck
      ((PE.one + PE.one) * (PE.var TreeN.zero * (PE.var TreeN.one +
        -PE.var (TreeN.succ TreeN.one)) + PE.one) +
        ((PE.one + PE.one) * PE.var TreeN.zero) * PE.var (TreeN.succ TreeN.one))
      ((PE.one + PE.one) * (PE.var TreeN.zero * PE.var TreeN.one + PE.one)) = true := by
    decide +kernel
theorem collective_response_prefix_affine (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (a c : Word (Child (TreeN.succ b))) (ha : Word.depth a = n) (hc : Word.depth c = n)
    (hne : a ≠ c) :
    natCast b * r182Resistance b n a c + ((𝟙 + 𝟙) * natCast b) *
      natCast (r165CommonPrefixDepth a c) = (𝟙 + 𝟙) * (natCast b * natCast n + 𝟙) := by
    rw [r182Resistance_scaled b n hb a c ha hc hne]
    exact polyCheck_sound (lookup [natCast b,natCast n,natCast (r165CommonPrefixDepth a c)])
      collective_prefix_cert
end LocalStar.Rootless
#print axioms LocalStar.Rootless.collective_response_prefix_affine
