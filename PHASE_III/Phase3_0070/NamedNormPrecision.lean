import Phase3_0069.NamedEdgeModulus

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree

def p3btNamedNormModulus (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k : TreeN) : TreeN :=
  p3bsNamedExhaustionModulus p A (TreeN.succ k + TreeN.succ k)

theorem p3bt_named_norm_squared_residual (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) (k n : TreeN)
    (hn : TreeN.PathLE (p3btNamedNormModulus p A k) n) :
    let U := omegaHaarNamedEnergy_class p A
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (r164EdgeProjection p (omegaEdgeExhaustion n) U)) ≤
      TreeR.ofQ (eps (K := QStar) (TreeN.succ k))*TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) := by
  have h := p3bs_named_residual p A (TreeN.succ k + TreeN.succ k) n hn
  dsimp only at h ⊢
  rw [eps_add,TreeR.ofQ_mul] at h
  exact h

theorem p3bt_completion_has_norm_modulus (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    ∃ μ : TreeN → TreeN, ∀ k n, TreeN.PathLE (μ k) n →
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (r164EdgeProjection p (omegaEdgeExhaustion n) U)) ≤
      TreeR.ofQ (eps (K := QStar) (TreeN.succ k))*TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) := by
  induction U using Quotient.ind with
  | _ A => exact ⟨p3btNamedNormModulus p A,p3bt_named_norm_squared_residual p A⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3btNamedNormModulus
#print axioms LocalStar.Rootless.p3bt_named_norm_squared_residual
#print axioms LocalStar.Rootless.p3bt_completion_has_norm_modulus
