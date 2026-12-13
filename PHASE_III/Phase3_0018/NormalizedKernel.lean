import Phase3_0017.MatrixEnergy
import ConsolidatedR84.SqrtTotal
import Foundation.Algebra

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL

def p3rRationalSquare (I : List TreeN) (w : TreeN → QStar) : QStar := sumL I (fun i => w i*w i)

theorem p3r_rational_square_pos (I : List TreeN) (w : TreeN → QStar)
    (h : ∃ i, InL i I ∧ w i ≠ 𝟘) : 𝟘 < p3rRationalSquare I w := by
  obtain ⟨i,hi,hn⟩ := h
  exact sumL_pos (fun j _ => LocalStar.mul_self_nonneg (w j)) hi (TField.mul_ne_zero' hn hn)

theorem p3r_embedded_square (I : List TreeN) (w : TreeN → QStar) :
    p3qVectorSquare I (fun i => TreeR.ofQ (w i)) = TreeR.ofQ (p3rRationalSquare I w) := by
  unfold p3qVectorSquare p3rRationalSquare
  rw [← SComplex.sumRL_ofQ]
  exact SComplex.sumRL_congr I (fun i _ => (TreeR.ofQ_mul (w i) (w i)).symm)

def p3rNormScale (I : List TreeN) (w : TreeN → QStar) : TreeR QStar :=
  r84C_sqrtR (TreeR.ofQ (TField.inv (p3rRationalSquare I w)))

def p3rNormalized (I : List TreeN) (w : TreeN → QStar) (i : TreeN) : TreeR QStar :=
  p3rNormScale I w * TreeR.ofQ (w i)

theorem p3r_scale_square (I : List TreeN) (v : TreeN → TreeR QStar) (a : TreeR QStar) :
    p3qVectorSquare I (fun i => a*v i) = (a*a)*p3qVectorSquare I v := by
  unfold p3qVectorSquare
  rw [← SComplex.sumRL_mul_left]
  exact SComplex.sumRL_congr I (fun i _ => (r84C_idP a (v i)).symm)

theorem p3r_normalized_square (I : List TreeN) (w : TreeN → QStar)
    (h : ∃ i, InL i I ∧ w i ≠ 𝟘) : p3qVectorSquare I (p3rNormalized I w) = 𝟙 := by
  have hp := p3r_rational_square_pos I w h
  have hinv := TOField.inv_pos hp
  unfold p3rNormalized
  rw [p3r_scale_square,p3r_embedded_square]
  unfold p3rNormScale
  rw [r84C_sqrtR_square _ (TreeR.ofQ_le_ofQ (TOField.le_of_lt hinv)),← TreeR.ofQ_mul,
    TField.inv_mul_cancel' (LocalStar.ne_zero_of_pos hp),TreeR.ofQ_one]

theorem p3r_matrix_scale (I : List TreeN) (A : TreeN → TreeN → TreeR QStar)
    (v : TreeN → TreeR QStar) (a : TreeR QStar) (i : TreeN) :
    p3qMatrixAction I A (fun j => a*v j) i = a*p3qMatrixAction I A v i := by
  unfold p3qMatrixAction
  rw [← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr
  intro j _
  dsimp only
  rw [← mul_assoc,mul_comm (A i j) a,mul_assoc]

theorem p3r_normalized_kernel (I : List TreeN) (B : TreeN → TreeN → QStar)
    (h : p3qRationalKernel I B) : ∃ v : TreeN → TreeR QStar, p3qVectorSquare I v = 𝟙 ∧
      ∀ i, InL i I → p3qMatrixAction I (fun i j => TreeR.ofQ (B i j)) v i = 𝟘 := by
  obtain ⟨w,hn,hk⟩ := h
  refine ⟨p3rNormalized I w,p3r_normalized_square I w hn,?_⟩
  intro i hi
  unfold p3rNormalized
  rw [p3r_matrix_scale]
  have he : p3qMatrixAction I (fun i j => TreeR.ofQ (B i j)) (fun j => TreeR.ofQ (w j)) i = 𝟘 := by
    unfold p3qMatrixAction
    calc
      _ = S I (fun j => TreeR.ofQ (B i j*w j)) := SComplex.sumRL_congr I (fun j _ => (TreeR.ofQ_mul (B i j) (w j)).symm)
      _ = 𝟘 := by rw [SComplex.sumRL_ofQ,hk i hi,TreeR.ofQ_zero]
  rw [he,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3rRationalSquare
#print axioms LocalStar.Rootless.p3r_rational_square_pos
#print axioms LocalStar.Rootless.p3r_embedded_square
#print axioms LocalStar.Rootless.p3rNormScale
#print axioms LocalStar.Rootless.p3rNormalized
#print axioms LocalStar.Rootless.p3r_scale_square
#print axioms LocalStar.Rootless.p3r_normalized_square
#print axioms LocalStar.Rootless.p3r_matrix_scale
#print axioms LocalStar.Rootless.p3r_normalized_kernel
