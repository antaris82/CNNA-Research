import Phase3_0018.Deflation
import ConsolidatedR67.HaarCompletenessSandwich
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL

theorem p3r_rclose_square (a b : TreeR QStar) (e : QStar) (h : TreeR.RClose a b e) :
    (a + -b)*(a + -b) ≤ TreeR.ofQ e*TreeR.ofQ e := by
  apply r67C_sq_le_of_abs_le
  · have h1 := TreeR.add_le_add_right (-b) h.1
    rw [add_comm b (TreeR.ofQ e),add_assoc,add_neg_cancel,add_zero] at h1
    exact h1
  · rw [r87C_idNegSub]
    have h2 := TreeR.add_le_add_right (-a) h.2
    rw [add_comm a (TreeR.ofQ e),add_assoc,add_neg_cancel,add_zero] at h2
    exact h2

theorem p3r_action_sub (I : List TreeN) (A B : TreeN → TreeN → TreeR QStar)
    (v : TreeN → TreeR QStar) (i : TreeN) :
    p3qMatrixAction I (fun j k => A j k + -B j k) v i = p3qMatrixAction I A v i + -p3qMatrixAction I B v i := by
  unfold p3qMatrixAction
  calc
    _ = S I (fun j => A i j*v j + -(B i j*v j)) := by
      apply SComplex.sumRL_congr
      intro j _
      dsimp only
      rw [right_distrib,neg_mul]
    _ = _ := by rw [SComplex.sumRL_add,SComplex.sumRL_neg]

theorem p3r_approx_kernel_bound (I : List TreeN) (A : TreeN → TreeN → TreeR QStar)
    (B : TreeN → TreeN → QStar) (e : QStar) (hB : p3qRationalKernel I B)
    (hclose : ∀ i j, InL i I → InL j I → TreeR.RClose (A i j) (TreeR.ofQ (B i j)) e) :
    ∃ v : TreeN → TreeR QStar, p3qVectorSquare I v = 𝟙 ∧
      p3qVectorSquare I (p3qMatrixAction I A v) ≤ S I (fun _ => S I (fun _ => TreeR.ofQ e*TreeR.ofQ e)) := by
  obtain ⟨v,hv,hk⟩ := p3r_normalized_kernel I B hB
  refine ⟨v,hv,?_⟩
  let C := fun i j => A i j + -TreeR.ofQ (B i j)
  have h := p3q_matrix_action_bound I C v (TreeR.ofQ e*TreeR.ofQ e)
    (fun i j hi hj => p3r_rclose_square _ _ e (hclose i j hi hj))
  rw [hv,mul_one] at h
  have he : p3qVectorSquare I (p3qMatrixAction I C v) = p3qVectorSquare I (p3qMatrixAction I A v) := by
    unfold p3qVectorSquare
    apply SComplex.sumRL_congr
    intro i hi
    have hact : p3qMatrixAction I C v i = p3qMatrixAction I A v i := by
      dsimp only [C]
      rw [p3r_action_sub,hk i hi,neg_zero,add_zero]
    rw [hact]
  rw [he] at h
  exact h

theorem p3r_frobenius_approx_bound (I : List TreeN) (hI : NodupL I) (A : TreeN → TreeN → TreeR QStar)
    (hc : p3qFiniteContraction I A) (v : TreeN → TreeR QStar) (hv : p3qVectorSquare I v = 𝟙)
    (e : TreeR QStar) (he : p3qVectorSquare I (p3qMatrixAction I A v) ≤ e) :
    p3rFrobeniusSquare I A + 𝟙 ≤ S I (fun _ => 𝟙) + e := by
  have hb := TreeR.add_le_add (p3r_deflated_bound I hI A hc v hv) he
  rw [add_assoc (p3rFrobeniusSquare I (p3rDeflatedMatrix I A v)) 𝟙,add_comm 𝟙 (p3qVectorSquare I (p3qMatrixAction I A v)),← add_assoc (p3rFrobeniusSquare I (p3rDeflatedMatrix I A v)),p3r_deflated_energy I A v hv] at hb
  exact hb

def p3rSize (I : List TreeN) : QStar := sumL I (fun _ => 𝟙)

theorem p3r_double_constant (I : List TreeN) (e : QStar) :
    S I (fun _ => S I (fun _ => TreeR.ofQ e*TreeR.ofQ e)) = TreeR.ofQ ((p3rSize I*p3rSize I)*(e*e)) := by
  have h (a : QStar) : S I (fun _ => TreeR.ofQ a) = TreeR.ofQ (p3rSize I*a) := by
    rw [SComplex.sumRL_ofQ]
    apply congrArg TreeR.ofQ
    unfold p3rSize
    rw [← sumL_mul_right]
    exact sumL_congr (fun _ _ => (one_mul a).symm)
  have hh : S I (fun _ => TreeR.ofQ e*TreeR.ofQ e) = TreeR.ofQ (p3rSize I*(e*e)) := by
    rw [← TreeR.ofQ_mul]
    exact h (e*e)
  calc
    _ = S I (fun _ => TreeR.ofQ (p3rSize I*(e*e))) := SComplex.sumRL_congr I (fun _ _ => hh)
    _ = _ := by rw [h (p3rSize I*(e*e)),mul_assoc (p3rSize I) (p3rSize I)]

theorem p3r_precision (I : List TreeN) (k : TreeN) : ∃ l : TreeN,
    S I (fun _ => S I (fun _ => TreeR.ofQ (eps (K := QStar) l)*TreeR.ofQ (eps l))) ≤ TreeR.ofQ (eps k) := by
  let r := p3rSize I
  let a := r*r+𝟙
  have hr : (𝟘 : QStar) ≤ r*r := LocalStar.mul_self_nonneg r
  have ha : (𝟘 : QStar) < a := by
    have h := TOField.add_le_add_right (𝟙 : QStar) hr
    rw [zero_add] at h
    exact TOField.lt_of_lt_of_le TOField.zero_lt_one h
  obtain ⟨l,hl⟩ := exists_eps_lt (TOField.mul_pos (eps_pos (K := QStar) k) (TOField.inv_pos ha))
  refine ⟨l,?_⟩
  rw [p3r_double_constant]
  apply TreeR.ofQ_le_ofQ
  have h1 : eps (K := QStar) l*eps l ≤ eps l := by
    have h := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) l) (eps_le_one l)
    rw [mul_one] at h
    exact h
  have h2 : r*r ≤ a := by
    have h := TOField.add_le_add_left (r*r) (TOField.le_of_lt (TOField.zero_lt_one (K := QStar)))
    rw [add_zero] at h
    exact h
  have h3 := TOField.mul_le_mul_of_nonneg_left hr h1
  have h4 := TOField.mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) l) h2
  have h5 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha) (TOField.le_of_lt hl)
  rw [mul_comm a (eps k*inv a),mul_assoc (eps k) (inv a) a,inv_mul_cancel' (LocalStar.ne_zero_of_pos ha),mul_one] at h5
  exact TOField.le_trans h3 (TOField.le_trans h4 h5)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3r_rclose_square
#print axioms LocalStar.Rootless.p3r_action_sub
#print axioms LocalStar.Rootless.p3r_approx_kernel_bound
#print axioms LocalStar.Rootless.p3r_frobenius_approx_bound
#print axioms LocalStar.Rootless.p3rSize
#print axioms LocalStar.Rootless.p3r_double_constant
#print axioms LocalStar.Rootless.p3r_precision
