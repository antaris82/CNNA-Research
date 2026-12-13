import Rootless_Global.G656HaarMarkedHolonomyFrame

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r176Simple_square (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (U : R174Vector p) :
    r175SimpleAction p A B (r175SimpleAction p A B U)=
      omegaHaarCompletion_neg p (r174PlaneProjection p A B U) := by
  have hh := r174Frame_coord p A B h (omegaHaarCompletion_pair p U B) (-omegaHaarCompletion_pair p U A)
  change r169Frame p A B
    (omegaHaarCompletion_pair p (r169Frame p A B (omegaHaarCompletion_pair p U B) (-omegaHaarCompletion_pair p U A)) B)
    (-(omegaHaarCompletion_pair p (r169Frame p A B (omegaHaarCompletion_pair p U B) (-omegaHaarCompletion_pair p U A)) A))=_
  rw [hh.2,hh.1]
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r174PlaneProjection
  rw [r169Frame_pair_right,omegaHaarCompletion_pair_neg_right,r169Frame_pair_right,neg_mul,neg_mul,neg_add]

def r176RotationPolynomial (p : OmegaNode TreeN.zero) (L : R165Endo p)
    (q : r173RotationCoord) (U : R174Vector p) :=
  omegaHaarCompletion_add p U
    (omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p (𝟙 + -q.1) (L (L U)))
      (omegaHaarCompletion_scale p (-q.2) (L U)))

theorem r176RotationPolynomial_cert :
    polyCheck
      (vv i0 + -((vv i1*vv i3)+(vv i2*vv i4)) +
        ((vv i5*vv i1 + -(vv i6*vv i2))*vv i3+(vv i6*vv i1+vv i5*vv i2)*vv i4))
      (vv i0+((PE.one + -vv i5)*(-((vv i1*vv i3)+(vv i2*vv i4)))+
        (-vv i6)*(vv i2*vv i3+(-vv i1)*vv i4)))=true := by decide +kernel

theorem r176AmbientRotation_polynomial (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) :
    r174AmbientRotation p A B q U=r176RotationPolynomial p (r175SimpleAction p A B) q U := by
  unfold r176RotationPolynomial
  rw [r176Simple_square p A B h U]
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r174AmbientRotation r174PlaneComplement r173RotationAction r175SimpleAction r174PlaneProjection
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,r169Frame_pair_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p V U,omegaHaarCompletion_pair p U A,
    omegaHaarCompletion_pair p U B,omegaHaarCompletion_pair p V A,omegaHaarCompletion_pair p V B,q.1,q.2])
    r176RotationPolynomial_cert

theorem r176BivAction_zero (p : OmegaNode TreeN.zero) (F : R175Frame p) (U : R174Vector p) :
    r175BivAction p F (Cliff.zeroB 𝟘) U=omegaHaarCompletion_zero p := by
  unfold r175BivAction
  have hh : Cliff.actG 𝟙 𝟙 𝟙 𝟙 (Cliff.zeroB 𝟘) (r175Coords p F U)=
      (⟨𝟘,𝟘,𝟘,𝟘⟩ : R175Coordinates) := by
    apply Cliff.v4_ext <;> simp only [Cliff.actG,Cliff.zeroB,zero_mul,neg_zero,add_zero]
  rw [hh]
  unfold r175Embed
  rw [r175ZeroFrame,r175ZeroFrame,omegaHaarCompletion_zero_add]

theorem r176BivAction_commute_of_zeroBracket (p : OmegaNode TreeN.zero) (F : R175Frame p)
    (B C : r175Biv) (h : r175Bracket B C=Cliff.zeroB 𝟘) (U : R174Vector p) :
    r175BivAction p F B (r175BivAction p F C U)=r175BivAction p F C (r175BivAction p F B U) := by
  have he := r175BivAction_bracket p F B C U
  change r175BivAction p F (r175Bracket B C) U=_ at he
  rw [h,r176BivAction_zero] at he
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mp he.symm

theorem r176RotationPolynomial_commute (p : OmegaNode TreeN.zero) (J L : R165Endo p)
    (hj : OmegaHaarSkewOperator p J) (h : ∀ U, J (L U)=L (J U))
    (q : r173RotationCoord) (U : R174Vector p) :
    J (r176RotationPolynomial p L q U)=r176RotationPolynomial p L q (J U) := by
  unfold r176RotationPolynomial
  rw [omegaHaarSkewOperator_add p J hj,omegaHaarSkewOperator_add p J hj,
    omegaHaarSkewOperator_scale p J hj,omegaHaarSkewOperator_scale p J hj,h (L U),h U]

theorem r176UnitaryRotation_commutes (p : OmegaNode TreeN.zero) (F : R175Frame p)
    (B : r175Biv) (hB : r175U2Member B) (q : r173RotationCoord) (U : R174Vector p) :
    let J := r175BivAction p F (Cliff.addB r175E12 r175E34)
    let L := r175BivAction p F B
    J (r176RotationPolynomial p L q U)=r176RotationPolynomial p L q (J U) := by
  dsimp only
  exact r176RotationPolynomial_commute p _ _ (r175BivAction_skew p F _) (fun V =>
    r176BivAction_commute_of_zeroBracket p F _ B ((r175Centralizer_iff B).mpr hB) V) q U

end Rootless
end LocalStar
