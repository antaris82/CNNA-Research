import Phase3_0049.CarrierTail

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

theorem p3az_rational_scalar_cancel (q : QStar) (hq : q ≠ 𝟘) (z : TreeR QStar)
    (hz : TreeR.ofQ q * z = 𝟘) : z = 𝟘 := by
  have he := congrArg (fun x : TreeR QStar => TreeR.ofQ (inv q) * x) hz
  rw [← mul_assoc,← TreeR.ofQ_mul,TField.inv_mul_cancel' hq,TreeR.ofQ_one,one_mul,mul_zero] at he
  exact he

theorem p3az_geometric_elimination (L : List QStar) (hL : NodupL L)
    (f : QStar → TreeN → TreeR QStar)
    (hf : ∀ q n, f q (TreeN.succ n) = TreeR.ofQ q * f q n)
    (hz : ∀ n, SComplex.sumRL L (fun q => f q n) = 𝟘) :
    ∀ q, InL q L → ∀ n, f q n = 𝟘 := by
  induction L generalizing f with
  | nil =>
    intro q hq
    exact hq.elim
  | cons a L ih =>
    let g : QStar → TreeN → TreeR QStar := fun q n => TreeR.ofQ (q + -a) * f q n
    have hg : ∀ q n, g q (TreeN.succ n) = TreeR.ofQ q * g q n := by
      intro q n
      unfold g
      rw [hf,mul_left_comm]
    have hsum (n : TreeN) : SComplex.sumRL (a::L) (fun q => g q n) = 𝟘 := by
      calc
        _ = SComplex.sumRL (a::L) (fun q => f q (TreeN.succ n) + -(TreeR.ofQ a * f q n)) := by
          apply SComplex.sumRL_congr
          intro q _
          unfold g
          rw [hf q n,TreeR.ofQ_add,TreeR.ofQ_neg,right_distrib,neg_mul]
        _ = _ := by
          rw [SComplex.sumRL_add,SComplex.sumRL_neg,SComplex.sumRL_mul_left,hz (TreeN.succ n),hz n,mul_zero,neg_zero,add_zero]
    have ht (n : TreeN) : SComplex.sumRL L (fun q => g q n) = 𝟘 := by
      have he := hsum n
      rw [SComplex.sumRL_cons] at he
      change TreeR.ofQ (a + -a) * f a n + SComplex.sumRL L (fun q => g q n) = 𝟘 at he
      rw [add_neg_cancel,TreeR.ofQ_zero,zero_mul,zero_add] at he
      exact he
    have hg0 := ih hL.2 g hg ht
    have htail : ∀ q, InL q L → ∀ n, f q n = 𝟘 := by
      intro q hq n
      have hqa : q + -a ≠ 𝟘 := by
        intro he
        have heq := CRing.eq_of_add_neg_eq_zero he
        exact hL.1 (heq ▸ hq)
      exact p3az_rational_scalar_cancel (q + -a) hqa (f q n) (hg0 q hq n)
    intro q hq n
    cases hq with
    | inl he =>
      subst q
      have he := hz n
      rw [SComplex.sumRL_cons,SComplex.sumRL_eq_zero L (fun j hj => htail j hj n),add_zero] at he
      exact he
    | inr hq => exact htail q hq n

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3az_rational_scalar_cancel
#print axioms LocalStar.Rootless.p3az_geometric_elimination
