import Phase3_0210.CompressedLeakageDecisions
import Phase3_0198.GenesisDRPRecordLogic
-- CL-53 (claim e912ee52d1644049acca8ef095580056): accepted candidate C53RecordBridge.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar

theorem c53_record_predicates (p : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (g : FFLateralSite) (hg : g.arity = TreeN.zero)
    (n : TreeN) (t : F) :
    (c53Leak p b d c w t = 𝟘 ↔ ffDRPLogicalRecord p g n t = 𝟘) ∧
    (𝟘 < c53Leak p b d c w t ↔ 𝟘 < ffDRPLogicalRecord p g n t) :=
  ⟨(c53_leak_zero p b d h c w t).trans (ff_logic_record_zero_iff p g hg n t).symm,
    (c53_leak_positive p b d h c w t).trans (ff_logic_record_positive_iff p g hg n t).symm⟩

end LocalStar.Rootless

