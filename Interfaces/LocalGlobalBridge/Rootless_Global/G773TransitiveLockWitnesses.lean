/-
Rev46 candidate (Claude): closed forms of the transitive lock witnesses.
Each theorem composes already kernel-checked library theorems; no new mathematics.
Status: kandidat (not imported by the productive Lake).
-/
import Rootless_Global.G206MonotoneModulusScope
import Rootless_Global.G747UnrestrictedRealGradientIntegration
import Rootless_Global.G754DecidedChoiceExactStrength
import Rootless_Global.G756FiniteArithChoiceStrength
import LocalStar.CompCompleteness
import LocalStar.FormClosedness
import LocalStar.ScalarStrength
import LocalStar.ScalarApprox
import LocalStar.L2Codes

namespace LocalStar.Rootless

/-- WIT-16 in closed form: the vertex type `OmegaNode TreeN.zero` is inhabited
by a spine node, so the nested response modulus principle yields `LPO` outright. -/
theorem r46NestedResponseModulus_lpo
    (h : OmegaNestedBoundedResponseModulus) : TreeR.LPO :=
  omega_lpo_of_all_nested_bounded_response_moduli h (.spine TreeZ.oneZ) TreeN.zero

theorem r46Pi1Choice_uniqueBinary
    (h : r32Pi1CountableChoice) : r29UniqueBinaryChoice :=
  r32DecidedChoice_iff_uniqueBinary.mp (r32DecidedChoice_of_pi1Choice h)

theorem r46Pi2Choice_uniqueBinary
    (h : r33Pi2CountableChoice) : r29UniqueBinaryChoice :=
  r32DecidedChoice_iff_uniqueBinary.mp (r33DecidedChoice_of_pi2Choice h)

theorem r46Sigma2Choice_uniqueBinary
    (h : r33Sigma2CountableChoice) : r29UniqueBinaryChoice :=
  r32DecidedChoice_iff_uniqueBinary.mp (r33DecidedChoice_of_sigma2Choice h)

theorem r46SquareCauchy_lpo
    (h : r28SquareCauchyPrinciple) : TreeR.LPO :=
  r28SquareCauchy_implies_lpo h

end LocalStar.Rootless

namespace LocalStar.Energy

/-- Scope as WIT-12: only `energyForm b` with `TreeN.one.PathLT b`. -/
theorem r46CompModFree_unrestricted {b : TreeN} (hb : TreeN.one.PathLT b)
    (h : CompModFreeComplete (energyForm b)) : TreeR.UnrestrictedCompleteness QStar :=
  he_scalar hb (complete_of_modFree h)

end LocalStar.Energy

namespace LocalStar.Scalar

/-- Scope: the scalar instance `QStar` only. -/
theorem r46CauchyPointApprox_unrestricted
    (h : CauchyPointApprox QStar) : TreeR.UnrestrictedCompleteness QStar :=
  complete_of_locatedChoice (scalar_locatedChoice_of_cauchyPointApprox h)

theorem r46CauchyPointApprox_formClosed {b : TreeN}
    (h : CauchyPointApprox QStar) : LocalStar.Energy.FormClosed b :=
  LocalStar.Energy.formClosed_of_locatedChoice' (scalar_locatedChoice_of_cauchyPointApprox h)

end LocalStar.Scalar

#check @LocalStar.Rootless.r46NestedResponseModulus_lpo
#print axioms LocalStar.Rootless.r46NestedResponseModulus_lpo
#print axioms LocalStar.Rootless.r46Pi1Choice_uniqueBinary
#print axioms LocalStar.Rootless.r46Pi2Choice_uniqueBinary
#print axioms LocalStar.Rootless.r46Sigma2Choice_uniqueBinary
#print axioms LocalStar.Rootless.r46SquareCauchy_lpo
#check @LocalStar.Energy.r46CompModFree_unrestricted
#print axioms LocalStar.Energy.r46CompModFree_unrestricted
#print axioms LocalStar.Scalar.r46CauchyPointApprox_unrestricted
#print axioms LocalStar.Scalar.r46CauchyPointApprox_formClosed
#check @LocalStar.Scalar.r46CauchyPointApprox_formClosed
