import Phase3_0056.ShellSeries

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => OmegaHaarAnchorIndex.root (r249Deep o b b (x::ρ))
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "P" => p3bdProjector o b x ρ
variable (c : Child (r248Arity b))
local notation "A" => r165ShellMode o t c.idx [c.idx]

def p3bfKappa : TreeR QStar := omegaRealTwo * E (P A) (P A)

theorem p3bf_kappa_energy_ratio : p3bfKappa o b x ρ c * E A A = E (P A) (P A) := by
  unfold p3bfKappa
  rw [p3be_singleton_shell_energy,p3bf_shell_half,mul_right_comm,r165Two_half,one_mul]

theorem p3bf_kappa_partial_as_parseval (n : TreeN) :
    p3bfKappaPartial b n = omegaRealTwo * p3gSquareSum (fun i => E (U i) A) n := by
  unfold p3bfKappaPartial p3gSquareSum
  rw [← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr
  intro i hi
  rw [p3bf_shell_coefficient_square o b x ρ i c,TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl

theorem p3bf_kappa_parseval : TreeR.ConvergesTo (fun n => p3bfKappaPartial b (p3gTwice n)) (p3bfKappa o b x ρ c) := by
  have h := TreeR.converges_mul (omegaRealConverges_constant omegaRealTwo) (p3be_global_parseval o b x ρ A)
  have he : (fun n => p3bfKappaPartial b (p3gTwice n)) =
      (fun n => omegaRealTwo * p3gSquareSum (fun i => E (U i) A) (p3gTwice n)) :=
    funext (fun n => p3bf_kappa_partial_as_parseval o b x ρ c (p3gTwice n))
  rw [he]
  exact h

theorem p3bf_kappa_tail (n : TreeN) :
    p3bfKappaPartial b n ≤ p3bfKappa o b x ρ c ∧
      p3bfKappa o b x ρ c ≤ p3bfKappaPartial b n + TreeR.ofQ (p3bfHalfRecip (b+n)) := by
  have h := p3bf_kappa_parseval o b x ρ c
  constructor
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨N,hN⟩ := h k
    let j := TreeN.maxN n N
    have hj : TreeN.PathLE n (p3gTwice j) := TreeN.le_trans (TreeN.le_maxN_left n N) (p3g_le_twice j)
    exact TreeR.le_trans (p3bf_partial_tail b n (p3gTwice j) hj).1 (hN j (TreeN.le_maxN_right n N)).1
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨N,hN⟩ := h k
    let j := TreeN.maxN n N
    have hj : TreeN.PathLE n (p3gTwice j) := TreeN.le_trans (TreeN.le_maxN_left n N) (p3g_le_twice j)
    have hp : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (p3bfHalfRecip (b+p3gTwice j)) :=
      TreeR.ofQ_le_ofQ (p3bf_half_recip_nonneg (b+p3gTwice j))
    have h1 := TreeR.add_le_add_left (p3bfKappaPartial b (p3gTwice j)) hp
    rw [add_zero] at h1
    exact TreeR.le_trans (hN j (TreeN.le_maxN_right n N)).2
      (TreeR.add_le_add_right (TreeR.ofQ (eps k)) (TreeR.le_trans h1 (p3bf_partial_tail b n (p3gTwice j) hj).2))

theorem p3bf_kappa_converges : TreeR.ConvergesTo (fun n => p3bfKappaPartial b n) (p3bfKappa o b x ρ c) := by
  intro k
  let N := TOField.archBound (eps (K := QStar) TreeN.one * inv (eps (K := QStar) k))
  refine ⟨N,fun n hn => ?_⟩
  have he : p3bfHalfRecip (b+n) ≤ eps (K := QStar) k := by
    unfold p3bfHalfRecip
    apply p3bb_reciprocal_modulus (eps (K := QStar) TreeN.one) k (TreeN.succ (b+n))
    exact TreeN.le_trans hn (TreeN.le_trans (by rw [TreeN.add_comm b n]; exact TreeN.le_add n b) (TreeN.le_succ (b+n)))
  have hp : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) k) := TreeR.ofQ_le_ofQ (eps_nonneg k)
  have h1 := TreeR.add_le_add_left (p3bfKappa o b x ρ c) hp
  rw [add_zero] at h1
  have h := p3bf_kappa_tail o b x ρ c n
  exact ⟨TreeR.le_trans h.1 h1,TreeR.le_trans h.2 (TreeR.add_le_add_left (p3bfKappaPartial b n) (TreeR.ofQ_le_ofQ he))⟩


theorem p3bf_half_recip_converges : TreeR.ConvergesTo (fun n => TreeR.ofQ (p3bfHalfRecip (b+n))) 𝟘 := by
  intro k
  let N := TOField.archBound (eps (K := QStar) TreeN.one * inv (eps (K := QStar) k))
  refine ⟨N,fun n hn => ?_⟩
  have he : p3bfHalfRecip (b+n) ≤ eps (K := QStar) k := by
    unfold p3bfHalfRecip
    apply p3bb_reciprocal_modulus (eps (K := QStar) TreeN.one) k (TreeN.succ (b+n))
    exact TreeN.le_trans hn (TreeN.le_trans (by rw [TreeN.add_comm b n]; exact TreeN.le_add n b) (TreeN.le_succ (b+n)))
  have hp : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (p3bfHalfRecip (b+n)) := TreeR.ofQ_le_ofQ (p3bf_half_recip_nonneg (b+n))
  have hq : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) k) := TreeR.ofQ_le_ofQ (eps_nonneg k)
  constructor
  · rw [zero_add]
    exact TreeR.ofQ_le_ofQ he
  · have hh := TreeR.add_le_add_left (TreeR.ofQ (p3bfHalfRecip (b+n))) hq
    rw [add_zero] at hh
    exact TreeR.le_trans hp hh

theorem p3bf_inv_square_series_converges :
    TreeR.ConvergesTo (fun n => p3bfInvSquarePartial b n) (p3bfKappa o b x ρ c + TreeR.ofQ (p3bfHalfRecip b)) := by
  have h := TreeR.converges_add
    (TreeR.converges_add (p3bf_kappa_converges o b x ρ c) (omegaRealConverges_constant (TreeR.ofQ (p3bfHalfRecip b))))
    (TreeR.converges_neg (p3bf_half_recip_converges b))
  have he : (fun n => (p3bfKappaPartial b n + TreeR.ofQ (p3bfHalfRecip b)) + -TreeR.ofQ (p3bfHalfRecip (b+n))) =
      (fun n => p3bfInvSquarePartial b n) := by
    funext n
    rw [p3bf_partial_formula,add_assoc,add_neg_cancel,add_zero]
  rw [he,neg_zero,add_zero] at h
  exact h

end

theorem p3bf_kappa_independent (b : TreeN) (o o' : OmegaNode TreeN.zero) (x x' : Child (r248Arity b))
    (ρ ρ' : R248Word b) (c c' : Child (r248Arity b)) : p3bfKappa o b x ρ c = p3bfKappa o' b x' ρ' c' :=
  TreeR.limit_unique (p3bf_kappa_converges o b x ρ c) (p3bf_kappa_converges o' b x' ρ' c')

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bfKappa
#print axioms LocalStar.Rootless.p3bf_kappa_energy_ratio
#print axioms LocalStar.Rootless.p3bf_kappa_partial_as_parseval
#print axioms LocalStar.Rootless.p3bf_kappa_parseval
#print axioms LocalStar.Rootless.p3bf_kappa_tail
#print axioms LocalStar.Rootless.p3bf_kappa_converges
#print axioms LocalStar.Rootless.p3bf_half_recip_converges
#print axioms LocalStar.Rootless.p3bf_inv_square_series_converges
#print axioms LocalStar.Rootless.p3bf_kappa_independent
