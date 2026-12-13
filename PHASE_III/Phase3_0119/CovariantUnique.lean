import Phase3_0100.GlobalCommutant
import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation



open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "S" => omegaHaarCompletion_scale g


theorem p3dt_covariant_implementation_scalar (σ : OmegaHaarAnchorIndex → OmegaHaarAnchorIndex)
    (A V : H → H)
    (hA : ∀ r x, P (σ r) (A x) = A (P r x))
    (hV : ∀ r x, V (P (σ r) x) = P r (V x))
    (ha : ∀ x y, V (A (omegaHaarCompletion_add g x y)) =
      omegaHaarCompletion_add g (V (A x)) (V (A y)))
    (hs : ∀ k x, V (A (S k x)) = S k (V (A x))) :
    ∃ k : TreeR QStar, ∀ x : H, V (A x) = S k x := by
  refine ⟨p3cxAnchorScalar g (fun x => V (A x)) ⟨g,TreeN.zero⟩, ?_⟩
  intro x
  have hc : R181SectorCommutant g (fun x => V (A x)) := by
    intro r u
    change V (A (P r u)) = P r (V (A u))
    rw [← hA r u, hV r (A u)]
  exact p3cx_global_real_commutant_scalar g (fun x => V (A x)) hc ha hs x


theorem p3dt_translation_implementation_scalar (t : TreeZ) (A V : H → H)
    (hA : ∀ r x, P (r237TranslateAnchor t r) (A x) = A (P r x))
    (hV : ∀ r x, V (P (r237TranslateAnchor t r) x) = P r (V x))
    (ha : ∀ x y, V (A (omegaHaarCompletion_add g x y)) =
      omegaHaarCompletion_add g (V (A x)) (V (A y)))
    (hs : ∀ k x, V (A (S k x)) = S k (V (A x))) :
    ∃ k : TreeR QStar, ∀ x : H, V (A x) = S k x :=
  p3dt_covariant_implementation_scalar g (r237TranslateAnchor t) A V hA hV ha hs

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dt_covariant_implementation_scalar
#print axioms LocalStar.Rootless.p3dt_translation_implementation_scalar
