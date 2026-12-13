import Phase3_0014.DirectedCoupling
import TreeAnalysis.RealOrderApartness
import TreeAnalysis.OrderedField

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3n_exchange_cert : polyCheck
    (((PE.var TreeN.zero * PE.var (TreeN.succ TreeN.zero)) +
      (PE.var (TreeN.succ (TreeN.succ TreeN.zero)) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) +
      -((PE.var TreeN.zero * PE.var (TreeN.succ (TreeN.succ TreeN.zero))) +
      (PE.var (TreeN.succ TreeN.zero) * PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
    ((PE.var TreeN.zero + -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) *
      (PE.var (TreeN.succ TreeN.zero) + -(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

theorem p3n_exchange_difference (a b c d : TreeR QStar) : a*b+c*d + -(a*c+b*d) = (a + -d)*(b + -c) :=
  polyCheck_sound (ρ := lookup [a,b,c,d]) p3n_exchange_cert

theorem p3n_exchange_strict (a b c d : TreeR QStar) (hda : d < a) (hcb : c < b) : a*c+b*d < a*b+c*d := by
  have h1 := TreeR.add_lt_add_right (-d) hda
  have h2 := TreeR.add_lt_add_right (-c) hcb
  rw [add_neg_cancel] at h1 h2
  have hp := TreeR.mul_pos h1 h2
  rw [← p3n_exchange_difference] at hp
  have h := TreeR.add_lt_add_right (a*c+b*d) hp
  rw [zero_add,sub_add_cancel'] at h
  exact h

theorem p3n_exchange_other_strict (a b c d : TreeR QStar) (hca : c < a) (hdb : d < b) : a*d+b*c < a*b+c*d := by
  have h := p3n_exchange_strict a b d c hca hdb
  rw [mul_comm d c] at h
  exact h

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "eval" => r181ResponseEval o
local notation "w" => (fun i j => E (D j) (eval (p3nDirectedExpr o b x ρ i j) (D i)))

theorem p3n_actual_exchange_cross (i j k l : TreeN) (hij : TreeN.PathLT i j) (hjk : TreeN.PathLT j k) (hkl : TreeN.PathLT k l) :
    w i k + w j l < w i j + w k l := by
  change E (D k) (eval (p3nDirectedExpr o b x ρ i k) (D i)) + E (D l) (eval (p3nDirectedExpr o b x ρ j l) (D j)) <
    E (D j) (eval (p3nDirectedExpr o b x ρ i j) (D i)) + E (D l) (eval (p3nDirectedExpr o b x ρ k l) (D k))
  rw [p3n_directed_forward_energy o b x ρ i k (TreeN.lt_trans hij hjk),p3n_directed_forward_energy o b x ρ j l (TreeN.lt_trans hjk hkl),
    p3n_directed_forward_energy o b x ρ i j hij,p3n_directed_forward_energy o b x ρ k l hkl]
  simp only [TreeR.ofQ_mul]
  exact p3n_exchange_strict _ _ _ _ (p3n_increment_decreases b x ρ i l (TreeN.lt_trans hij (TreeN.lt_trans hjk hkl)))
    (p3n_increment_decreases b x ρ j k hjk)

theorem p3n_actual_exchange_nested (i j k l : TreeN) (hij : TreeN.PathLT i j) (hjk : TreeN.PathLT j k) (hkl : TreeN.PathLT k l) :
    w i l + w j k < w i j + w k l := by
  change E (D l) (eval (p3nDirectedExpr o b x ρ i l) (D i)) + E (D k) (eval (p3nDirectedExpr o b x ρ j k) (D j)) <
    E (D j) (eval (p3nDirectedExpr o b x ρ i j) (D i)) + E (D l) (eval (p3nDirectedExpr o b x ρ k l) (D k))
  rw [p3n_directed_forward_energy o b x ρ i l (TreeN.lt_trans hij (TreeN.lt_trans hjk hkl)),p3n_directed_forward_energy o b x ρ j k hjk,
    p3n_directed_forward_energy o b x ρ i j hij,p3n_directed_forward_energy o b x ρ k l hkl]
  simp only [TreeR.ofQ_mul]
  exact p3n_exchange_other_strict _ _ _ _ (p3n_increment_decreases b x ρ i k (TreeN.lt_trans hij hjk))
    (p3n_increment_decreases b x ρ j l (TreeN.lt_trans hjk hkl))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3n_exchange_difference
#print axioms LocalStar.Rootless.p3n_exchange_strict
#print axioms LocalStar.Rootless.p3n_exchange_other_strict
#print axioms LocalStar.Rootless.p3n_actual_exchange_cross
#print axioms LocalStar.Rootless.p3n_actual_exchange_nested
