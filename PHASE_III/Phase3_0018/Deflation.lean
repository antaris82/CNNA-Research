import Phase3_0018.NormalizedKernel
import Phase3_0016.TransferLoss

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn
local notation "S" => SComplex.sumRL

def p3rDot (I : List TreeN) (v f : TreeN → TreeR QStar) : TreeR QStar := S I (fun i => v i*f i)

def p3rDelta (i j : TreeN) : TreeR QStar := TreeR.ofQ (pt i j)

private theorem p3r_expand_cert : polyCheck
    ((PE.var i0 + -(PE.var i1*PE.var i2))*(PE.var i0 + -(PE.var i1*PE.var i2)))
    ((PE.var i0*PE.var i0 + -((PE.var i2+PE.var i2)*(PE.var i1*PE.var i0))) +
      ((PE.var i2*PE.var i2)*(PE.var i1*PE.var i1))) = true := by decide +kernel

theorem p3r_expand_square (a b z : TreeR QStar) :
    (a + -(b*z))*(a + -(b*z)) = (a*a + -((z+z)*(b*a))) + (z*z)*(b*b) :=
  polyCheck_sound (ρ := lookup [a,b,z]) p3r_expand_cert

private theorem p3r_cancel_cert : polyCheck
    ((((PE.var i0 + -((PE.var i1+PE.var i1)*PE.var i1)) + PE.var i1*PE.var i1) + PE.var i1*PE.var i1))
    (PE.var i0) = true := by decide +kernel

theorem p3r_cancel_square (a z : TreeR QStar) :
    ((a + -((z+z)*z)) + z*z) + z*z = a := polyCheck_sound (ρ := lookup [a,z]) p3r_cancel_cert

theorem p3r_deflate_square (I : List TreeN) (v f : TreeN → TreeR QStar)
    (hv : p3qVectorSquare I v = 𝟙) (z : TreeR QStar) (hz : p3rDot I v f = z) :
    p3qVectorSquare I (fun i => f i + -(v i*z)) + z*z = p3qVectorSquare I f := by
  have he : p3qVectorSquare I (fun i => f i + -(v i*z)) =
      (p3qVectorSquare I f + -((z+z)*p3rDot I v f)) + (z*z)*p3qVectorSquare I v := by
    unfold p3qVectorSquare p3rDot
    calc
      _ = S I (fun i => (f i*f i + -((z+z)*(v i*f i))) + (z*z)*(v i*v i)) :=
        SComplex.sumRL_congr I (fun i _ => p3r_expand_square (f i) (v i) z)
      _ = _ := by rw [SComplex.sumRL_add,SComplex.sumRL_add,SComplex.sumRL_neg,SComplex.sumRL_mul_left,SComplex.sumRL_mul_left]
  rw [he,hv,hz,mul_one]
  exact p3r_cancel_square _ _

theorem p3r_delta_dot (I : List TreeN) (hI : NodupL I) (v : TreeN → TreeR QStar)
    (i : TreeN) (hi : InL i I) : p3rDot I v (p3rDelta i) = v i := by
  unfold p3rDot p3rDelta
  calc
    _ = S I (fun j => TreeR.ofQ (pt i j)*v j) := SComplex.sumRL_congr I (fun j _ => mul_comm _ _)
    _ = _ := SComplex.sumRL_pt_mem hI hi v

theorem p3r_delta_square (I : List TreeN) (hI : NodupL I) (i : TreeN) (hi : InL i I) :
    p3qVectorSquare I (p3rDelta i) = 𝟙 := by
  change p3rDot I (p3rDelta i) (p3rDelta i) = 𝟙
  rw [p3r_delta_dot I hI _ i hi]
  unfold p3rDelta
  rw [pt_self,TreeR.ofQ_one]

theorem p3r_action_delta_deflate (I : List TreeN) (hI : NodupL I) (A : TreeN → TreeN → TreeR QStar)
    (v : TreeN → TreeR QStar) (i j : TreeN) (hj : InL j I) :
    p3qMatrixAction I A (fun k => p3rDelta j k + -(v k*v j)) i = A i j + -(v j*p3qMatrixAction I A v i) := by
  unfold p3qMatrixAction
  calc
    _ = S I (fun k => A i k*p3rDelta j k + -(v j*(A i k*v k))) := by
      apply SComplex.sumRL_congr
      intro k _
      dsimp only
      rw [left_distrib,mul_neg,← mul_assoc,mul_comm (A i k*v k) (v j)]
    _ = _ := by
      rw [SComplex.sumRL_add,SComplex.sumRL_neg,SComplex.sumRL_mul_left]
      change p3rDot I (A i) (p3rDelta j) + -(v j*S I (fun k => A i k*v k)) = _
      rw [p3r_delta_dot I hI _ j hj]

theorem p3r_deflated_input (I : List TreeN) (hI : NodupL I) (v : TreeN → TreeR QStar)
    (hv : p3qVectorSquare I v = 𝟙) (j : TreeN) (hj : InL j I) :
    p3qVectorSquare I (fun k => p3rDelta j k + -(v k*v j)) + v j*v j = 𝟙 := by
  rw [p3r_deflate_square I v (p3rDelta j) hv (v j) (p3r_delta_dot I hI v j hj)]
  exact p3r_delta_square I hI j hj

def p3rFrobeniusSquare (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) : TreeR QStar :=
  S I (fun i => p3qVectorSquare I (A i))

def p3rDeflatedMatrix (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) (v : TreeN → TreeR QStar) (i j : TreeN) : TreeR QStar :=
  A i j + -(v j*p3qMatrixAction I A v i)

theorem p3r_deflated_energy (I : List TreeN) (A : TreeN → TreeN → TreeR QStar) (v : TreeN → TreeR QStar)
    (hv : p3qVectorSquare I v = 𝟙) :
    p3rFrobeniusSquare I (p3rDeflatedMatrix I A v) + p3qVectorSquare I (p3qMatrixAction I A v) = p3rFrobeniusSquare I A := by
  unfold p3rFrobeniusSquare
  change S I (fun i => p3qVectorSquare I (p3rDeflatedMatrix I A v i)) + S I (fun i => p3qMatrixAction I A v i*p3qMatrixAction I A v i) = _
  rw [← SComplex.sumRL_add]
  apply SComplex.sumRL_congr
  intro i _
  unfold p3rDeflatedMatrix
  apply p3r_deflate_square I v (A i) hv
  unfold p3rDot p3qMatrixAction
  exact SComplex.sumRL_congr I (fun j _ => mul_comm _ _)

theorem p3r_deflated_bound (I : List TreeN) (hI : NodupL I) (A : TreeN → TreeN → TreeR QStar)
    (hc : p3qFiniteContraction I A) (v : TreeN → TreeR QStar) (hv : p3qVectorSquare I v = 𝟙) :
    p3rFrobeniusSquare I (p3rDeflatedMatrix I A v) + 𝟙 ≤ S I (fun _ => 𝟙) := by
  have he : p3rFrobeniusSquare I (p3rDeflatedMatrix I A v) =
      S I (fun j => p3qVectorSquare I (p3qMatrixAction I A (fun k => p3rDelta j k + -(v k*v j)))) := by
    unfold p3rFrobeniusSquare p3qVectorSquare
    rw [SComplex.sumRL_swap (fun i j => p3rDeflatedMatrix I A v i j*p3rDeflatedMatrix I A v i j) I I]
    apply SComplex.sumRL_congr
    intro j hj
    apply SComplex.sumRL_congr
    intro i _
    dsimp only [p3rDeflatedMatrix]
    rw [p3r_action_delta_deflate I hI A v i j hj]
  rw [he]
  have hb : S I (fun j => p3qVectorSquare I (p3qMatrixAction I A (fun k => p3rDelta j k + -(v k*v j)))) + p3qVectorSquare I v ≤ S I (fun _ => 𝟙) := by
    change S I (fun j => p3qVectorSquare I (p3qMatrixAction I A (fun k => p3rDelta j k + -(v k*v j)))) + S I (fun j => v j*v j) ≤ _
    rw [← SComplex.sumRL_add]
    apply SComplex.sumRL_le
    intro j hj
    have hb' := TreeR.add_le_add_right (v j*v j) (hc (fun k => p3rDelta j k + -(v k*v j)))
    rw [p3r_deflated_input I hI v hv j hj] at hb'
    exact hb'
  rw [hv] at hb
  exact hb

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3rDot
#print axioms LocalStar.Rootless.p3rDelta
#print axioms LocalStar.Rootless.p3r_expand_square
#print axioms LocalStar.Rootless.p3r_cancel_square
#print axioms LocalStar.Rootless.p3r_deflate_square
#print axioms LocalStar.Rootless.p3r_delta_dot
#print axioms LocalStar.Rootless.p3r_delta_square
#print axioms LocalStar.Rootless.p3r_action_delta_deflate
#print axioms LocalStar.Rootless.p3r_deflated_input
#print axioms LocalStar.Rootless.p3rFrobeniusSquare
#print axioms LocalStar.Rootless.p3rDeflatedMatrix
#print axioms LocalStar.Rootless.p3r_deflated_energy
#print axioms LocalStar.Rootless.p3r_deflated_bound
