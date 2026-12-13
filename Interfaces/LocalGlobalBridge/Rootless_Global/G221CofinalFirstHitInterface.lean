import Rootless_Global.G211CofinalEnergyError
import Rootless_Global.G206MonotoneModulusScope
import Rootless_Global.G0j2GlobalEnergyCore

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Every prescribed primitive edge eventually contributes its exact cost
    as a lower bound to any cofinal finite-terminal free response. -/
theorem omegaCofinalResponse_eventually_dominates_edge
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (g : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n →
      omegaEdgeCost TreeN.zero g (v, c) ≤
        (omegaSolvedTerminalChain anchor terminals ha hnested g).energy n := by
  obtain ⟨i, hi⟩ := hcofinal v
  obtain ⟨j, hj⟩ := hcofinal (omegaStep TreeN.zero v c)
  refine ⟨TreeN.maxN i j, ?_⟩
  intro n hn
  have hvin : InL v (terminals n) :=
    hnested i n (TreeN.le_of_maxN_le_left hn) v hi
  have hcin : InL (omegaStep TreeN.zero v c) (terminals n) :=
    hnested j n (TreeN.le_of_maxN_le_right hn) _ hj
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  have hv : C.potential n v = g v :=
    (omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g).1 v hvin
  have hc : C.potential n (omegaStep TreeN.zero v c) =
      g (omegaStep TreeN.zero v c) :=
    (omegaFiniteFreeResponse_solve_data_correct anchor (terminals n) (ha n) g).1 _ hcin
  have heq : omegaEdgeCost TreeN.zero (C.potential n) (v, c) =
      omegaEdgeCost TreeN.zero g (v, c) := by
    unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
    rw [hv, hc]
  have hsingle : NodupL ([(v, c)] : List (OmegaOrientedEdge TreeN.zero)) :=
    ⟨(fun h => h.elim), trivial⟩
  have hb : omegaEnergyOn TreeN.zero (C.potential n) [(v, c)] ≤ C.energy n :=
    (C.optimal n).2.1 [(v, c)] hsingle
  rw [omegaEnergyOn_singleton, heq] at hb
  exact hb

/-- The LPO-obstruction requires a genuinely constructed first-hit coding.
    These fields are proof obligations, *not* asserted properties of Ω. -/
structure OmegaCofinalFirstHitEncoding
    (terminals : TreeN → List (OmegaNode TreeN.zero)) where
  data : (TreeN → Bool) → OmegaNode TreeN.zero → QStar
  fuel : TreeN → TreeN
  bounded : ∀ p, omegaBoundedEnergy TreeN.zero (data p)
  silent : ∀ p n,
    p (TreeQ.findFirst p (fuel n)) = false →
      ∀ x, InL x (terminals n) → data p x = 𝟘
  hit : ∀ p k, p k = true →
    ∃ v : OmegaNode TreeN.zero, ∃ c : TreeN,
      omegaEdgeCost TreeN.zero (data p) (v, c) = 𝟙

/-- A uniform constructive modulus principle for a genuinely kofinal Ω-chain
    implies LPO, *provided* one constructs the explicit bounded first-hit
    coding above. The existence of such a coding is NOT assumed globally. -/
theorem omegaCofinalModuli_imply_LPO_of_firstHitEncoding
    (anchor : OmegaNode TreeN.zero)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (ha : ∀ n, InL anchor (terminals n))
    (hnested : ∀ n m, TreeN.PathLE n m →
      ∀ v, InL v (terminals n) → InL v (terminals m))
    (hcofinal : ∀ v, ∃ n, InL v (terminals n))
    (enc : OmegaCofinalFirstHitEncoding terminals)
    (H : ∀ g, omegaBoundedEnergy TreeN.zero g →
      ∃ μ, TOField.IsModulus
        (omegaSolvedTerminalChain anchor terminals ha hnested g).energy μ) :
    TreeR.LPO := by
  intro p
  let g := enc.data p
  let C := omegaSolvedTerminalChain anchor terminals ha hnested g
  obtain ⟨μ, hμ⟩ := H g (enc.bounded p)
  let k := TreeN.succ TreeN.zero
  let N := μ k
  cases hn : p (TreeQ.findFirst p (enc.fuel N)) with
  | true =>
      exact Or.inl ⟨TreeQ.findFirst p (enc.fuel N), hn⟩
  | false =>
      apply Or.inr
      intro t
      apply TreeR.bool_false_of_ne_true
      intro ht
      obtain ⟨v, c, he⟩ := enc.hit p t ht
      obtain ⟨K, hK⟩ :=
        omegaCofinalResponse_eventually_dominates_edge
          anchor terminals ha hnested hcofinal g v c
      let m := TreeN.maxN N K
      have hmn : TreeN.PathLE N m := TreeN.le_maxN_left N K
      have hmk : TreeN.PathLE K m := TreeN.le_maxN_right N K
      have hlow : 𝟙 ≤ C.energy m := by
        have hh := hK m hmk
        rw [he] at hh
        exact hh
      have hzero : C.energy N = 𝟘 := by
        have hz : ∀ x, InL x (terminals N) → g x = 𝟘 :=
          enc.silent p N hn
        have hr := C.optimal N
        change OmegaFiniteFreeResponse (terminals N) g
          (C.potential N) (C.energy N) at hr
        exact (omegaPrimitiveFreeResponse_const_unique (terminals N)
          ⟨anchor, ha N⟩ g _ 𝟘 _ hz hr).2
      have hmod := hμ k m N hmn (TreeN.le_refl N)
      rw [hzero, neg_zero, add_zero] at hmod
      have hnonneg : 𝟘 ≤ C.energy m :=
        TOField.le_trans TOField.zero_le_one hlow
      rw [TOField.abs_of_zero_le hnonneg] at hmod
      have hlt : eps (K := QStar) k < 𝟙 := by
        change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
        rw [← eps_zero]
        exact eps_succ_lt TreeN.zero
      exact TOField.not_lt_of_le (TOField.le_trans hlow hmod) hlt

end Rootless
end LocalStar
