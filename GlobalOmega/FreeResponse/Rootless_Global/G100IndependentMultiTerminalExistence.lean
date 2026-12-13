import Rootless_Global.G99UnconditionalVariationalSplit

open ListOps

namespace LocalStar
namespace Rootless

/-- Candidate for unconditional independent primitive-Omega response
    existence on every nonempty finite terminal list. Its proof depends
    exclusively on the computed hull, branch energy comparison and strong
    structural induction, never on a LocalStar chart existence theorem. -/
theorem omegaFiniteFreeResponse_exists_independent
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (g : OmegaNode TreeN.zero → QStar) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E := by
  exact omegaFiniteFreeResponse_exists_of_conditional_split
    (fun a ts data hat w htw hnot hSub =>
      omegaFiniteFreeResponse_splitStep a ts data hat w htw hnot hSub)
    anchor vs ha g

end Rootless
end LocalStar
