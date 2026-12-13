import Phase3_0118.RegionalAccess

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "Z" => omegaHaarCompletion_zero g
local notation "ev" => r181ResponseEval g
local notation "W" => p3dkPrimitiveWordExpr

def p3trClamped (a : OmegaHaarAnchorIndex) (X : R165Endo g) (x : H) : H :=
  P a (X (P a x))

theorem p3tr_disjoint_clamped_zero (a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (A D : R165Endo g) (hA : A Z = Z) (x : H) :
    p3trClamped g a A (p3trClamped g b D x) = Z := by
  unfold p3trClamped
  rw [omegaHaarCompletion_reminimize_disjoint_zero g a b _ hd, hA,
    omegaHaarCompletion_reminimize_zero]

theorem p3tr_disjoint_common_read (a b : OmegaHaarAnchorIndex)
    (hd : R251EdgeDisjoint a b) (U V : R165Endo g) (hU : ∀ x, U (V x) = x)
    (hV : V Z = Z) (x : H) :
    V (P a (U (V (P b (U x))))) = Z := by
  rw [hU, omegaHaarCompletion_reminimize_disjoint_zero g a b _ hd, hV]

theorem p3tr_word_retains (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (ha : ∀ b, InL b w → p3accBoundaryAlphabet a b) (x y : H) :
    B (P a (ev (W w) x)) (P a (ev (W w) y)) = B (P a x) (P a y) := by
  have hc : ∀ z, P a (ev (W w) z) = ev (W w) (P a z) := by
    intro z
    induction w generalizing z with
    | nil => rfl
    | cons b w ih =>
      change P a (ev (r186ReflectionExpr b) (ev (W w) z)) =
        ev (r186ReflectionExpr b) (ev (W w) (P a z))
      rw [r186ReflectionExpr_eval,
        (p3acc_boundary_reflection_commute_iff g a b).mpr (ha b (Or.inl rfl)),
        ih (fun d hd => ha d (Or.inr hd)) z]
      rw [r186ReflectionExpr_eval]
  rw [hc x, hc y, p3dk_primitive_word_pair]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3tr_disjoint_clamped_zero
#print axioms LocalStar.Rootless.p3tr_disjoint_common_read
#print axioms LocalStar.Rootless.p3tr_word_retains

#print axioms LocalStar.Rootless.p3trClamped
