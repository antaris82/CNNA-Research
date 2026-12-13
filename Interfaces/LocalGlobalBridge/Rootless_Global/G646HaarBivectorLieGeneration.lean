import Rootless_Global.G645HaarSimpleRotationBivectors

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

abbrev r175Biv := Cliff.Biv R175Scalar

def r175Bracket {K : Type} [CRing K] (B C : Cliff.Biv K) : Cliff.Biv K := Cliff.bbrG 𝟙 𝟙 𝟙 𝟙 B C
def r175E12 : r175Biv := ⟨𝟙,𝟘,𝟘,𝟘,𝟘,𝟘⟩
def r175E13 : r175Biv := ⟨𝟘,𝟙,𝟘,𝟘,𝟘,𝟘⟩
def r175E23 : r175Biv := ⟨𝟘,𝟘,𝟙,𝟘,𝟘,𝟘⟩
def r175E14 : r175Biv := ⟨𝟘,𝟘,𝟘,𝟙,𝟘,𝟘⟩
def r175E24 : r175Biv := ⟨𝟘,𝟘,𝟘,𝟘,𝟙,𝟘⟩
def r175E34 : r175Biv := ⟨𝟘,𝟘,𝟘,𝟘,𝟘,𝟙⟩

def r175Second (a b c d : R175Scalar) : r175Biv := ⟨a,𝟘,c,b,𝟘,d⟩
def r175Off (b c : R175Scalar) : r175Biv := ⟨𝟘,𝟘,c,b,𝟘,𝟘⟩
def r175Diag (a d : R175Scalar) : r175Biv := ⟨a,𝟘,𝟘,𝟘,𝟘,d⟩
def r175PEE12 : Cliff.Biv PE := ⟨PE.one,PE.zero,PE.zero,PE.zero,PE.zero,PE.zero⟩
def r175PEE13 : Cliff.Biv PE := ⟨PE.zero,PE.one,PE.zero,PE.zero,PE.zero,PE.zero⟩
def r175PEE23 : Cliff.Biv PE := ⟨PE.zero,PE.zero,PE.one,PE.zero,PE.zero,PE.zero⟩
def r175PEE14 : Cliff.Biv PE := ⟨PE.zero,PE.zero,PE.zero,PE.one,PE.zero,PE.zero⟩
def r175PEE24 : Cliff.Biv PE := ⟨PE.zero,PE.zero,PE.zero,PE.zero,PE.one,PE.zero⟩
def r175PEE34 : Cliff.Biv PE := ⟨PE.zero,PE.zero,PE.zero,PE.zero,PE.zero,PE.one⟩
def r175PESecond (a b c d : PE) : Cliff.Biv PE := ⟨a,PE.zero,c,b,PE.zero,d⟩
def r175PEOff (b c : PE) : Cliff.Biv PE := ⟨PE.zero,PE.zero,c,b,PE.zero,PE.zero⟩
def r175PEDiag (a d : PE) : Cliff.Biv PE := ⟨a,PE.zero,PE.zero,PE.zero,PE.zero,d⟩
def r175PEBracket (B C : Cliff.Biv PE) : Cliff.Biv PE := Cliff.bbrG PE.one PE.one PE.one PE.one B C

theorem r175DiagonalExtract_cert : Cliff.checkB (Cliff.addB (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3)) (r175PEBracket r175PEE12 (r175PEBracket r175PEE12 (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3))))) (r175PEDiag (vv i0) (vv i3))=true := by decide +kernel
theorem r175DiagonalExtract (a b c d : R175Scalar) : Cliff.addB (r175Second a b c d) (r175Bracket r175E12 (r175Bracket r175E12 (r175Second a b c d))) = r175Diag a d :=
  Cliff.eqB_of_check (lookup [a,b,c,d]) r175DiagonalExtract_cert

theorem r175OffExtract_cert : Cliff.checkB (Cliff.addB (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3)) (Cliff.negB (r175PEDiag (vv i0) (vv i3)))) (r175PEOff (vv i1) (vv i2))=true := by decide +kernel
theorem r175OffExtract (a b c d : R175Scalar) : Cliff.addB (r175Second a b c d) (Cliff.negB (r175Diag a d)) = r175Off b c :=
  Cliff.eqB_of_check (lookup [a,b,c,d]) r175OffExtract_cert

theorem r175E34Extract_cert : Cliff.checkB (Cliff.addB (r175PEDiag (vv i0) (vv i1)) (Cliff.negB (Cliff.smulB (vv i0) r175PEE12))) (Cliff.smulB (vv i1) r175PEE34)=true := by decide +kernel
theorem r175E34Extract (a d : R175Scalar) : Cliff.addB (r175Diag a d) (Cliff.negB (Cliff.smulB a r175E12)) = Cliff.smulB d r175E34 :=
  Cliff.eqB_of_check (lookup [a,d]) r175E34Extract_cert

theorem r175OffFirst_cert : Cliff.checkB (r175PEBracket r175PEE12 (r175PEOff (vv i0) (vv i1))) (Cliff.addB (Cliff.smulB (vv i1) r175PEE13) (Cliff.smulB (-(vv i0)) r175PEE24))=true := by decide +kernel
theorem r175OffFirst (b c : R175Scalar) : r175Bracket r175E12 (r175Off b c) = Cliff.addB (Cliff.smulB c r175E13) (Cliff.smulB (-b) r175E24) :=
  Cliff.eqB_of_check (lookup [b,c]) r175OffFirst_cert

theorem r175OffSecond_cert : Cliff.checkB (r175PEBracket r175PEE34 (r175PEOff (vv i0) (vv i1))) (Cliff.addB (Cliff.smulB (vv i0) r175PEE13) (Cliff.smulB (-(vv i1)) r175PEE24))=true := by decide +kernel
theorem r175OffSecond (b c : R175Scalar) : r175Bracket r175E34 (r175Off b c) = Cliff.addB (Cliff.smulB b r175E13) (Cliff.smulB (-c) r175E24) :=
  Cliff.eqB_of_check (lookup [b,c]) r175OffSecond_cert

theorem r175Mixed13Extract_cert : Cliff.checkB (Cliff.addB (Cliff.smulB (vv i0) (r175PEBracket r175PEE34 (r175PEOff (vv i0) (vv i1)))) (Cliff.negB (Cliff.smulB (vv i1) (r175PEBracket r175PEE12 (r175PEOff (vv i0) (vv i1)))))) (Cliff.smulB ((vv i0)*(vv i0) + -((vv i1)*(vv i1))) r175PEE13)=true := by decide +kernel
theorem r175Mixed13Extract (b c : R175Scalar) : Cliff.addB (Cliff.smulB b (r175Bracket r175E34 (r175Off b c))) (Cliff.negB (Cliff.smulB c (r175Bracket r175E12 (r175Off b c)))) = Cliff.smulB (b*b + -(c*c)) r175E13 :=
  Cliff.eqB_of_check (lookup [b,c]) r175Mixed13Extract_cert

theorem r175Mixed24Extract_cert : Cliff.checkB (Cliff.addB (Cliff.smulB (vv i1) (r175PEBracket r175PEE34 (r175PEOff (vv i0) (vv i1)))) (Cliff.negB (Cliff.smulB (vv i0) (r175PEBracket r175PEE12 (r175PEOff (vv i0) (vv i1)))))) (Cliff.smulB ((vv i0)*(vv i0) + -((vv i1)*(vv i1))) r175PEE24)=true := by decide +kernel
theorem r175Mixed24Extract (b c : R175Scalar) : Cliff.addB (Cliff.smulB c (r175Bracket r175E34 (r175Off b c))) (Cliff.negB (Cliff.smulB b (r175Bracket r175E12 (r175Off b c)))) = Cliff.smulB (b*b + -(c*c)) r175E24 :=
  Cliff.eqB_of_check (lookup [b,c]) r175Mixed24Extract_cert

theorem r175E23Extract_cert : Cliff.checkB (r175PEBracket r175PEE13 r175PEE12) (r175PEE23)=true := by decide +kernel
theorem r175E23Extract : r175Bracket r175E13 r175E12 = r175E23 :=
  Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r175E23Extract_cert

theorem r175E14Extract_cert : Cliff.checkB (r175PEBracket r175PEE12 r175PEE24) (r175PEE14)=true := by decide +kernel
theorem r175E14Extract : r175Bracket r175E12 r175E24 = r175E14 :=
  Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r175E14Extract_cert

theorem r175ComplexCommutator_cert : Cliff.checkB (r175PEBracket (Cliff.addB r175PEE12 r175PEE34) (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3))) (Cliff.smulB ((vv i1)+(vv i2)) (Cliff.addB r175PEE13 (Cliff.negB r175PEE24)))=true := by decide +kernel
theorem r175ComplexCommutator (a b c d : R175Scalar) : r175Bracket (Cliff.addB r175E12 r175E34) (r175Second a b c d) = Cliff.smulB (b+c) (Cliff.addB r175E13 (Cliff.negB r175E24)) :=
  Cliff.eqB_of_check (lookup [a,b,c,d]) r175ComplexCommutator_cert

theorem r175ScaleCancelForm_cert : Cliff.checkB (Cliff.smulB (vv i0) (Cliff.smulB (vv i1) r175PEE34)) (Cliff.smulB ((vv i0)*(vv i1)) r175PEE34)=true := by decide +kernel
theorem r175ScaleCancelForm (k l : R175Scalar) : Cliff.smulB k (Cliff.smulB l r175E34) = Cliff.smulB (k*l) r175E34 :=
  Cliff.eqB_of_check (lookup [k,l]) r175ScaleCancelForm_cert

theorem r175Scale_twice (k l : R175Scalar) (B : r175Biv) :
    Cliff.smulB k (Cliff.smulB l B)=Cliff.smulB (k*l) B := by
  apply Cliff.biv_ext <;> exact (mul_assoc _ _ _).symm

theorem r175Scale_one (B : r175Biv) : Cliff.smulB 𝟙 B=B := by
  apply Cliff.biv_ext <;> exact one_mul _

structure r175Closed (S : r175Biv → Prop) : Prop where
  plus : ∀ B C, S B → S C → S (Cliff.addB B C)
  scale : ∀ k B, S B → S (Cliff.smulB k B)
  minus : ∀ B, S B → S (Cliff.negB B)
  bracket : ∀ B C, S B → S C → S (r175Bracket B C)

theorem r175Closed_cancelScale (S : r175Biv → Prop) (h : r175Closed S) (k l : R175Scalar) (B : r175Biv)
    (hi : k*l=𝟙) (hm : S (Cliff.smulB l B)) : S B := by
  have hs := h.scale k _ hm
  rw [r175Scale_twice,hi,r175Scale_one] at hs
  exact hs

theorem r175Nonconformal_sixGenerators (S : r175Biv → Prop) (h : r175Closed S)
    (a b c d di ei : R175Scalar) (hd : di*d=𝟙) (he : ei*(b*b + -(c*c))=𝟙)
    (hX : S r175E12) (hY : S (r175Second a b c d)) :
    S r175E12 ∧ S r175E13 ∧ S r175E23 ∧ S r175E14 ∧ S r175E24 ∧ S r175E34 := by
  have hz := h.plus _ _ hY (h.bracket _ _ hX (h.bracket _ _ hX hY))
  rw [r175DiagonalExtract] at hz
  have ho := h.plus _ _ hY (h.minus _ hz)
  rw [r175OffExtract] at ho
  have hd' := h.plus _ _ hz (h.minus _ (h.scale a _ hX))
  rw [r175E34Extract] at hd'
  have h34 := r175Closed_cancelScale S h di d r175E34 hd hd'
  have h1 := h.bracket _ _ hX ho
  have h2 := h.bracket _ _ h34 ho
  have h13' := h.plus _ _ (h.scale b _ h2) (h.minus _ (h.scale c _ h1))
  rw [r175Mixed13Extract] at h13'
  have h24' := h.plus _ _ (h.scale c _ h2) (h.minus _ (h.scale b _ h1))
  rw [r175Mixed24Extract] at h24'
  have h13 := r175Closed_cancelScale S h ei _ r175E13 he h13'
  have h24 := r175Closed_cancelScale S h ei _ r175E24 he h24'
  have h23 := h.bracket _ _ h13 hX
  rw [r175E23Extract] at h23
  have h14 := h.bracket _ _ hX h24
  rw [r175E14Extract] at h14
  exact ⟨hX,h13,h23,h14,h24,h34⟩

def r175U2 {K : Type} [Neg K] (a d b k : K) : Cliff.Biv K := ⟨a,k,-b,b,k,d⟩

def r175U2Member (B : r175Biv) : Prop := B.b13=B.b24 ∧ B.b23= -B.b14

theorem r175U2Member_eq (B : r175Biv) (h : r175U2Member B) : B=r175U2 B.b12 B.b34 B.b14 B.b13 := by
  apply Cliff.biv_ext
  · rfl
  · rfl
  · exact h.2
  · rfl
  · exact h.1.symm
  · rfl

theorem r175U2_mem (a d b k : R175Scalar) : r175U2Member (r175U2 a d b k) := ⟨rfl,rfl⟩

theorem r175U2_bracket_cert : Cliff.checkB
    (r175PEBracket (r175U2 (vv i0) (vv i1) (vv i2) (vv i3)) (r175U2 (vv i4) (vv i5) (vv i6) (vv i7)))
    (r175U2
      ((vv i6*vv i3+vv i6*vv i3)+ -(vv i7*vv i2+vv i7*vv i2))
      (-(vv i6*vv i3+vv i6*vv i3)+(vv i7*vv i2+vv i7*vv i2))
      (-(vv i4*vv i3)+vv i5*vv i3+vv i7*vv i0+ -(vv i7*vv i1))
      (vv i4*vv i2+ -(vv i6*vv i0)+vv i6*vv i1+ -(vv i5*vv i2)))=true := by decide +kernel

theorem r175U2_bracket_mem (a d b k A D B K : R175Scalar) :
    r175U2Member (r175Bracket (r175U2 a d b k) (r175U2 A D B K)) := by
  have h : r175Bracket (r175U2 a d b k) (r175U2 A D B K)=
    r175U2 ((B*k+B*k)+ -(K*b+K*b)) (-(B*k+B*k)+(K*b+K*b))
      (- (A*k)+D*k+K*a+ -(K*d)) (A*b + -(B*a)+B*d+ -(D*b)) :=
    Cliff.eqB_of_check (lookup [a,d,b,k,A,D,B,K]) r175U2_bracket_cert
  rw [h]
  exact r175U2_mem _ _ _ _

theorem r175U2_closed : r175Closed r175U2Member := by
  constructor
  · intro B C hB hC
    change B.b13+C.b13=B.b24+C.b24 ∧ B.b23+C.b23= -(B.b14+C.b14)
    rw [hB.1,hC.1,hB.2,hC.2,neg_add]
    exact ⟨rfl,rfl⟩
  · intro k B hB
    change k*B.b13=k*B.b24 ∧ k*B.b23= -(k*B.b14)
    rw [hB.1,hB.2,mul_neg]
    exact ⟨rfl,rfl⟩
  · intro B hB
    change -B.b13= -B.b24 ∧ -B.b23= -(-B.b14)
    rw [hB.1,hB.2]
    exact ⟨rfl,rfl⟩
  · intro B C hB hC
    have h := r175U2_bracket_mem B.b12 B.b34 B.b14 B.b13 C.b12 C.b34 C.b14 C.b13
    rw [← r175U2Member_eq B hB,← r175U2Member_eq C hC] at h
    exact h


theorem r175ConformalFour_cert : Cliff.checkB (Cliff.smulB (vv i0) (r175PEOff PE.one (-PE.one))) (r175PEOff (vv i0) (-(vv i0)))=true := by decide +kernel

theorem r175ConformalFour_scale (b : R175Scalar) : Cliff.smulB b (r175Off 𝟙 (-𝟙))=r175Off b (-b) :=
  Cliff.eqB_of_check (lookup [b]) r175ConformalFour_cert

theorem r175ConformalBracket_cert : Cliff.checkB (r175PEBracket r175PEE12 (r175PEOff PE.one (-PE.one)))
    (Cliff.negB (Cliff.addB r175PEE13 r175PEE24))=true := by decide +kernel

theorem r175ConformalBracket : r175Bracket r175E12 (r175Off 𝟙 (-𝟙))=Cliff.negB (Cliff.addB r175E13 r175E24) :=
  Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r175ConformalBracket_cert

theorem r175Conformal_fourGenerators (S : r175Biv → Prop) (h : r175Closed S)
    (a b d di bi : R175Scalar) (hd : di*d=𝟙) (hb : bi*b=𝟙)
    (hX : S r175E12) (hY : S (r175Second a b (-b) d)) :
    S r175E12 ∧ S r175E34 ∧ S (r175Off 𝟙 (-𝟙)) ∧ S (Cliff.addB r175E13 r175E24) := by
  have hz := h.plus _ _ hY (h.bracket _ _ hX (h.bracket _ _ hX hY))
  rw [r175DiagonalExtract] at hz
  have ho := h.plus _ _ hY (h.minus _ hz)
  rw [r175OffExtract,← r175ConformalFour_scale] at ho
  have hd' := h.plus _ _ hz (h.minus _ (h.scale a _ hX))
  rw [r175E34Extract] at hd'
  have h34 := r175Closed_cancelScale S h di d r175E34 hd hd'
  have hO := r175Closed_cancelScale S h bi b (r175Off 𝟙 (-𝟙)) hb ho
  have hn := h.bracket _ _ hX hO
  rw [r175ConformalBracket] at hn
  have hp := h.minus _ hn
  have hnn : Cliff.negB (Cliff.negB (Cliff.addB r175E13 r175E24))=Cliff.addB r175E13 r175E24 := by
    apply Cliff.biv_ext <;> exact neg_neg _
  rw [hnn] at hp
  exact ⟨hX,h34,hO,hp⟩

theorem r175Six_span (S : r175Biv → Prop) (h : r175Closed S)
    (h1 : S r175E12) (h2 : S r175E13) (h3 : S r175E23) (h4 : S r175E14) (h5 : S r175E24) (h6 : S r175E34) (B : r175Biv) : S B := by
  have hs := h.plus _ _ (h.plus _ _ (h.plus _ _ (h.scale B.b12 _ h1) (h.scale B.b13 _ h2))
    (h.plus _ _ (h.scale B.b23 _ h3) (h.scale B.b14 _ h4))) (h.plus _ _ (h.scale B.b24 _ h5) (h.scale B.b34 _ h6))
  have he : Cliff.addB (Cliff.addB (Cliff.addB (Cliff.smulB B.b12 r175E12) (Cliff.smulB B.b13 r175E13))
    (Cliff.addB (Cliff.smulB B.b23 r175E23) (Cliff.smulB B.b14 r175E14)))
    (Cliff.addB (Cliff.smulB B.b24 r175E24) (Cliff.smulB B.b34 r175E34))=B := by
    apply Cliff.biv_ext <;> simp only [Cliff.addB,Cliff.smulB,r175E12,r175E13,r175E23,r175E14,r175E24,r175E34,
      mul_one,mul_zero,add_zero,zero_add]
  rw [he] at hs
  exact hs

theorem r175Four_span (S : r175Biv → Prop) (h : r175Closed S)
    (h1 : S r175E12) (h2 : S r175E34) (h3 : S (r175Off 𝟙 (-𝟙)))
    (h4 : S (Cliff.addB r175E13 r175E24)) (B : r175Biv) (hB : r175U2Member B) : S B := by
  have hs := h.plus _ _ (h.plus _ _ (h.scale B.b12 _ h1) (h.scale B.b34 _ h2))
    (h.plus _ _ (h.scale B.b14 _ h3) (h.scale B.b13 _ h4))
  have he : Cliff.addB (Cliff.addB (Cliff.smulB B.b12 r175E12) (Cliff.smulB B.b34 r175E34))
    (Cliff.addB (Cliff.smulB B.b14 (r175Off 𝟙 (-𝟙))) (Cliff.smulB B.b13 (Cliff.addB r175E13 r175E24)))=B := by
    apply Cliff.biv_ext <;> simp only [Cliff.addB,Cliff.smulB,r175E12,r175E34,r175Off,r175E13,r175E24,
      mul_one,mul_zero,add_zero,zero_add,mul_neg,hB.1,hB.2]
  rw [he] at hs
  exact hs

end Rootless
end LocalStar
