import LocalStar.ZornG2Roots

open CSR CRing TField TOField

namespace LocalStar.Zorn

/-- The diagonal subalgebra equals its Lie normalizer in the given rational
derivation algebra. The bracket convention here puts the diagonal input first. -/
theorem run2B06_cartanNormalizer_iff (X : DerParam) :
    (∀ a b : QStar, InCartan ((cartan a b).bracket X)) ↔ InCartan X := by
  constructor
  · intro hn r
    refine coord_zero_of_ne (l := rootWt r) (m := Wt.zero) ?_ (rootWt_ne_zero r)
    intro a b
    calc
      wev (rootWt r) a b * coordG (B14.rt r) (cd X) =
          coordG (B14.rt r) (cd ((cartan a b).bracket X)) :=
        (coord_adH (B14.rt r) a b X).symm
      _ = 𝟘 := hn a b r
      _ = wev Wt.zero a b * coordG (B14.rt r) (cd X) := by
        rw [wev_zeroWt, zero_mul]
  · intro hX a b
    rw [(centralizer_cartan X).mpr hX a b]
    exact cartan_subalgebra.1

/-- One nonzero diagonal probe may miss an entire root line. -/
theorem run2B06_singularDiagonal_counterexample :
    (cartan 𝟙 𝟘).bracket (rootVec R12.v2) = DerParam.zero ∧
      ¬ InCartan (rootVec R12.v2) := by
  constructor
  · rw [bracket_cartan_v2, smul_zero_left]
  · intro h
    have e := h R12.v2
    change coordG (B14.rt R12.v2) (cd (basis (B14.rt R12.v2))) = 𝟘 at e
    rw [cd_basis] at e
    change (𝟙 : QStar) = 𝟘 at e
    exact zero_ne_one e.symm

end LocalStar.Zorn

#print axioms LocalStar.Zorn.run2B06_cartanNormalizer_iff
#print axioms LocalStar.Zorn.run2B06_singularDiagonal_counterexample
