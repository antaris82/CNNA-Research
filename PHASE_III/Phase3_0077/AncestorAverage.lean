import Phase3_0076.AncestorFit
import Phase3_0017.OddRationalKernel
import Rootless_Ends.H1e5aBackwardRaySimple

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open LocalStar.Wired Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "U" => r163EdgeUnit p
local notation "D" => omegaHaarCompletion_difference p
local notation "F" => p3bFiniteLinearSum p
local notation "a" => (fun n : TreeN => (TreeR.ofQ (inv (natCast (TreeN.succ n))) : TreeR QStar))

theorem p3ca_ancestor_edge_injective (v : OmegaNode TreeN.zero) {m n : TreeN}
    (h : p3bzAncestorEdge v m = p3bzAncestorEdge v n) : m = n := by
  have he := congrArg Prod.fst h
  change omegaParentIter TreeN.zero v (TreeN.succ m) = omegaParentIter TreeN.zero v (TreeN.succ n) at he
  exact TreeN.succ_injective (omegaParentIter_injective TreeN.zero v he)

private theorem coeff_one (n : TreeN) : p3bzAncestorCoeff TreeN.zero n = 𝟙 := by
  unfold p3bzAncestorCoeff
  change TreeR.ofQ (pw (inv (natCast TreeN.one)) n) = _
  rw [natCast_one,inv_one,pw_one_base,TreeR.ofQ_one]

private theorem average_coeff (n : TreeN) : a n * TreeR.ofQ (natCast (countL (p3gPrefix (TreeN.succ n)))) = 𝟙 := by
  rw [p3q_prefix_count,← TreeR.ofQ_mul,inv_mul_cancel' (natCast_succ_ne_zero (K := QStar) n),TreeR.ofQ_one]

def p3caAncestorAverage (v : OmegaNode TreeN.zero) (cs : TreeN → List TreeN) (n : TreeN) : H :=
  F (p3gPrefix (TreeN.succ n)) (fun k => p3bzAncestorFit p v TreeN.zero cs (TreeN.succ k)) (fun _ => a n)

theorem p3ca_ancestor_average_span (v : OmegaNode TreeN.zero) (cs : TreeN → List TreeN) (n : TreeN)
    (allowed : OmegaNode TreeN.zero → List TreeN → Prop)
    (hn : ∀ k, NodupL (cs k)) (hc : ∀ k, ¬ InL (p3bzAncestorEdge v k).2 (cs k))
    (hq : ∀ k, countL (cs k) = TreeN.one)
    (ha : ∀ k B, NodupL B → countL B = TreeN.one →
      (∀ d, InL d B → InL d ((p3bzAncestorEdge v k).2::cs k)) → allowed (p3bzAncestorEdge v k).1 B) :
    P3bzMarkSpan p TreeN.one allowed (p3caAncestorAverage p v cs n) := by
  unfold p3caAncestorAverage
  apply p3bz_mark_span_sum
  intro k _
  exact p3bz_ancestor_fit_span p v TreeN.zero cs allowed hn hc hq ha (TreeN.succ k)

theorem p3ca_ancestor_average_residual (v : OmegaNode TreeN.zero) (cs : TreeN → List TreeN) (n : TreeN)
    (hq : ∀ k, countL (cs k) = TreeN.one) :
    D (U (p3bzAncestorEdge v TreeN.zero)) (p3caAncestorAverage p v cs n) =
      F (p3gPrefix (TreeN.succ n)) (fun k => U (p3bzAncestorEdge v (TreeN.succ k))) (fun _ => a n) := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  let A := U (p3bzAncestorEdge v TreeN.zero)
  let B := fun k => U (p3bzAncestorEdge v (TreeN.succ k))
  let I := p3gPrefix (TreeN.succ n)
  unfold p3caAncestorAverage
  rw [omegaHaarCompletion_pair_difference_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  rw [SComplex.sumRL_congr (g := fun k => a n * (E Z A + -E Z (B k))) I (fun k _ => by
    rw [p3bz_ancestor_fit_vector p v TreeN.zero cs hq,coeff_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_pair_difference_right])]
  rw [SComplex.sumRL_mul_left,SComplex.sumRL_add,SComplex.sumRL_neg]
  have he : SComplex.sumRL I (fun _ => E Z A) = TreeR.ofQ (natCast (countL I)) * E Z A := by
    rw [SComplex.sumRL_congr (g := fun _ => E Z A * 𝟙) I (fun _ _ => (mul_one _).symm),SComplex.sumRL_mul_left,r164RealSumOnes,mul_comm]
  rw [he,left_distrib,← mul_assoc,average_coeff n,one_mul,mul_neg,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add,← SComplex.sumRL_mul_left]

theorem p3ca_ancestor_average_energy (v : OmegaNode TreeN.zero) (cs : TreeN → List TreeN) (n : TreeN)
    (hq : ∀ k, countL (cs k) = TreeN.one) :
    let R := D (U (p3bzAncestorEdge v TreeN.zero)) (p3caAncestorAverage p v cs n)
    E R R = a n := by
  dsimp only
  rw [p3ca_ancestor_average_residual p v cs n hq]
  let I := p3gPrefix (TreeN.succ n)
  let B := fun k => U (p3bzAncestorEdge v (TreeN.succ k))
  let R := F I B (fun _ => a n)
  have ho : ∀ i j, InL i I → InL j I → i ≠ j → E (B i) (B j) = 𝟘 := by
    intro i j _ _ h
    apply r163EdgeUnit_pair_distinct
    intro he
    exact h (TreeN.succ_injective (p3ca_ancestor_edge_injective v he.symm))
  change E R R = _
  rw [show E R R = SComplex.sumRL I (fun k => a n * E R (B k)) from p3b_finite_linear_sum_pair p I B _ R]
  rw [SComplex.sumRL_congr (g := fun _ => a n * (a n * 𝟙)) I (fun k hk => by
    rw [omegaHaarCompletion_pair_comm p R (B k),p3b_orthogonal_coefficient p I (p3g_prefix_nodup _) B _ ho k hk,r163EdgeUnit_pair_self])]
  rw [mul_one,SComplex.sumRL_congr (g := fun _ => (a n * a n) * 𝟙) I (fun _ _ => (mul_one _).symm),
    SComplex.sumRL_mul_left,r164RealSumOnes,mul_assoc,average_coeff n,mul_one]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ca_ancestor_edge_injective
#print axioms LocalStar.Rootless.p3caAncestorAverage
#print axioms LocalStar.Rootless.p3ca_ancestor_average_span
#print axioms LocalStar.Rootless.p3ca_ancestor_average_residual
#print axioms LocalStar.Rootless.p3ca_ancestor_average_energy
