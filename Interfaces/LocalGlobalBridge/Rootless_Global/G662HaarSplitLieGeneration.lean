import Rootless_Global.G660HaarSignedLieGeneration

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r177SplitCoordinates (a d b k : R175Scalar) : r175Biv := ⟨a,k,-b,b,-k,d⟩
def r177SplitPECoordinates (a d b k : PE) : Cliff.Biv PE := ⟨a,k,-b,b,-k,d⟩
def r177SplitMember (B : r175Biv) : Prop := B.b13= -B.b24 ∧ B.b23= -B.b14

theorem r177Split_mixed_cert : Cliff.checkB
    (r177SPEBracket (r175PEE12) (r177SPEBracket (r175PEE12) (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3))))
    (r175PEOff (vv i1) (vv i2))=true := by decide +kernel

theorem r177Split_mixed (a b c d : R175Scalar) :
    r177SBracket (r175E12) (r177SBracket (r175E12) (r175Second a b c d)) = r175Off b c := by
  have h := Cliff.eqB_of_check (lookup [a,b,c,d]) r177Split_mixed_cert
  exact h

theorem r177Split_diag_cert : Cliff.checkB
    (Cliff.addB (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3)) (Cliff.negB (r175PEOff (vv i1) (vv i2))))
    (r175PEDiag (vv i0) (vv i3))=true := by decide +kernel

theorem r177Split_diag (a b c d : R175Scalar) :
    Cliff.addB (r175Second a b c d) (Cliff.negB (r175Off b c)) = r175Diag a d := by
  have h := Cliff.eqB_of_check (lookup [a,b,c,d]) r177Split_diag_cert
  exact h

theorem r177Split_extract13_cert : Cliff.checkB
    (Cliff.addB (Cliff.smulB (-(vv i0)) (r177SPEBracket (r175PEE34) (r175PEOff (vv i0) (vv i1)))) (Cliff.negB (Cliff.smulB (-(vv i1)) (r177SPEBracket (r175PEE12) (r175PEOff (vv i0) (vv i1))))))
    (Cliff.smulB ((vv i0)*(vv i0) + -((vv i1)*(vv i1))) (r175PEE13))=true := by decide +kernel

theorem r177Split_extract13 (b c : R175Scalar) :
    Cliff.addB (Cliff.smulB (-b) (r177SBracket (r175E34) (r175Off b c))) (Cliff.negB (Cliff.smulB (-c) (r177SBracket (r175E12) (r175Off b c)))) = Cliff.smulB (b*b + -(c*c)) (r175E13) := by
  have h := Cliff.eqB_of_check (lookup [b,c]) r177Split_extract13_cert
  exact h

theorem r177Split_extract24_cert : Cliff.checkB
    (Cliff.addB (Cliff.smulB ((vv i1)) (r177SPEBracket (r175PEE34) (r175PEOff (vv i0) (vv i1)))) (Cliff.negB (Cliff.smulB ((vv i0)) (r177SPEBracket (r175PEE12) (r175PEOff (vv i0) (vv i1))))))
    (Cliff.smulB ((vv i0)*(vv i0) + -((vv i1)*(vv i1))) (r175PEE24))=true := by decide +kernel

theorem r177Split_extract24 (b c : R175Scalar) :
    Cliff.addB (Cliff.smulB (c) (r177SBracket (r175E34) (r175Off b c))) (Cliff.negB (Cliff.smulB (b) (r177SBracket (r175E12) (r175Off b c)))) = Cliff.smulB (b*b + -(c*c)) (r175E24) := by
  have h := Cliff.eqB_of_check (lookup [b,c]) r177Split_extract24_cert
  exact h

theorem r177Split_E23_cert : Cliff.checkB
    (r177SPEBracket (r175PEE12) (r175PEE13))
    (Cliff.negB (r175PEE23))=true := by decide +kernel

theorem r177Split_E23  :
    r177SBracket (r175E12) (r175E13) = Cliff.negB (r175E23) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Split_E23_cert
  exact h

theorem r177Split_E14_cert : Cliff.checkB
    (r177SPEBracket (r175PEE12) (r175PEE24))
    (Cliff.negB (r175PEE14))=true := by decide +kernel

theorem r177Split_E14  :
    r177SBracket (r175E12) (r175E24) = Cliff.negB (r175E14) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Split_E14_cert
  exact h

theorem r177Split_conformalBracket_cert : Cliff.checkB
    (r177SPEBracket (r175PEE12) (r175PEOff PE.one (-PE.one)))
    (Cliff.addB (r175PEE13) (Cliff.negB (r175PEE24)))=true := by decide +kernel

theorem r177Split_conformalBracket  :
    r177SBracket (r175E12) (r175Off 𝟙 (-𝟙)) = Cliff.addB (r175E13) (Cliff.negB (r175E24)) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Split_conformalBracket_cert
  exact h

theorem r177Split_offScale_cert : Cliff.checkB
    (Cliff.smulB ((vv i0)) (r175PEOff PE.one (-PE.one)))
    (r175PEOff (vv i0) (-(vv i0)))=true := by decide +kernel

theorem r177Split_offScale (b : R175Scalar) :
    Cliff.smulB (b) (r175Off 𝟙 (-𝟙)) = r175Off b (-b) := by
  have h := Cliff.eqB_of_check (lookup [b]) r177Split_offScale_cert
  exact h

theorem r177Split_diagonal_off (S : r175Biv → Prop) (hS : r177Closed r177SplitSigns S)
    (a b c d : R175Scalar) (hd : 𝟘 < d) (hL : S r175E12) (hM : S (r175Second a b c d)) :
    S r175E34 ∧ S (r175Off b c) := by
  have ho := hS.bracket _ _ hL (hS.bracket _ _ hL hM)
  change S (r177SBracket r175E12 (r177SBracket r175E12 (r175Second a b c d))) at ho
  rw [r177Split_mixed] at ho
  have hz := hS.plus _ _ hM (hS.minus _ ho)
  rw [r177Split_diag] at hz
  have hh := hS.plus _ _ hz (hS.minus _ (hS.scale a _ hL))
  rw [r175E34Extract] at hh
  obtain ⟨di,hdi⟩ := r177Positive_leftInverse d hd
  exact ⟨r177Closed_cancelScale _ S hS di d r175E34 hdi hh,ho⟩

theorem r177Split_sixGenerators (S : r175Biv → Prop) (hS : r177Closed r177SplitSigns S)
    (a b c d : R175Scalar) (hd : 𝟘 < d) (ha : TreeR.RApart (b*b + -(c*c)) 𝟘)
    (hL : S r175E12) (hM : S (r175Second a b c d)) (B : r175Biv) : S B := by
  obtain ⟨hR,ho⟩ := r177Split_diagonal_off S hS a b c d hd hL hM
  have hLO := hS.bracket _ _ hL ho
  change S (r177SBracket r175E12 (r175Off b c)) at hLO
  have hRO := hS.bracket _ _ hR ho
  change S (r177SBracket r175E34 (r175Off b c)) at hRO
  have h13' := hS.plus _ _ (hS.scale (-b) _ hRO) (hS.minus _ (hS.scale (-c) _ hLO))
  rw [r177Split_extract13] at h13'
  have h24' := hS.plus _ _ (hS.scale c _ hRO) (hS.minus _ (hS.scale b _ hLO))
  rw [r177Split_extract24] at h24'
  obtain ⟨k,hk⟩ := TreeR.exists_inv_of_apart ha
  have hi := (mul_comm k (b*b + -(c*c))).trans hk
  have h13 := r177Closed_cancelScale _ S hS k _ r175E13 hi h13'
  have h24 := r177Closed_cancelScale _ S hS k _ r175E24 hi h24'
  have h23 := hS.bracket _ _ hL h13
  change S (r177SBracket r175E12 r175E13) at h23
  rw [r177Split_E23] at h23
  have h14 := hS.bracket _ _ hL h24
  change S (r177SBracket r175E12 r175E24) at h14
  rw [r177Split_E14] at h14
  exact r177Six_span _ S hS hL h13 (r177Closed_negNeg _ S hS _ h23)
    (r177Closed_negNeg _ S hS _ h14) h24 hR B

theorem r177Split_fourGenerators (S : r175Biv → Prop) (hS : r177Closed r177SplitSigns S)
    (a b d : R175Scalar) (hb : 𝟘 < b) (hd : 𝟘 < d)
    (hL : S r175E12) (hM : S (r175Second a b (-b) d)) :
    S r175E12 ∧ S r175E34 ∧ S (r175Off 𝟙 (-𝟙)) ∧ S (Cliff.addB r175E13 (Cliff.negB r175E24)) := by
  obtain ⟨hR,ho⟩ := r177Split_diagonal_off S hS a b (-b) d hd hL hM
  rw [← r177Split_offScale] at ho
  obtain ⟨bi,hbi⟩ := r177Positive_leftInverse b hb
  have hO := r177Closed_cancelScale _ S hS bi b _ hbi ho
  have hK := hS.bracket _ _ hL hO
  change S (r177SBracket r175E12 (r175Off 𝟙 (-𝟙))) at hK
  rw [r177Split_conformalBracket] at hK
  exact ⟨hL,hR,hO,hK⟩

theorem r177SplitMember_eq (B : r175Biv) (h : r177SplitMember B) :
    B=r177SplitCoordinates B.b12 B.b34 B.b14 B.b13 := by
  apply Cliff.biv_ext
  · rfl
  · rfl
  · exact h.2
  · rfl
  · show B.b24 = -B.b13
    rw [h.1,neg_neg]
  · rfl

theorem r177Split_mem (a d b k : R175Scalar) : r177SplitMember (r177SplitCoordinates a d b k) := by
  constructor
  · change k= -(-k)
    rw [neg_neg]
  · rfl

theorem r177Split_bracket_closed_cert : Cliff.checkB
    (r177SPEBracket (r177SplitPECoordinates (vv i0) (vv i1) (vv i2) (vv i3)) (r177SplitPECoordinates (vv i4) (vv i5) (vv i6) (vv i7)))
    (r177SplitPECoordinates ((((vv i6)*(vv i3)+(vv i6)*(vv i3)))+(-(((vv i7)*(vv i2)+(vv i7)*(vv i2))))) ((-(((vv i6)*(vv i3)+(vv i6)*(vv i3))))+(((vv i7)*(vv i2)+(vv i7)*(vv i2)))) ((-((vv i4)*(vv i3)))+((vv i5)*(vv i3))+((vv i7)*(vv i0))+(-((vv i7)*(vv i1)))) ((-((vv i4)*(vv i2)))+((vv i6)*(vv i0))+(-((vv i6)*(vv i1)))+((vv i5)*(vv i2))))=true := by decide +kernel

theorem r177Split_bracket_closed (a d b k A D B K : R175Scalar) :
    r177SBracket (r177SplitCoordinates a d b k) (r177SplitCoordinates A D B K) = r177SplitCoordinates (((B*k+B*k))+(-((K*b+K*b)))) ((-((B*k+B*k)))+((K*b+K*b))) ((-(A*k))+(D*k)+(K*a)+(-(K*d))) ((-(A*b))+(B*a)+(-(B*d))+(D*b)) := by
  have h := Cliff.eqB_of_check (lookup [a,d,b,k,A,D,B,K]) r177Split_bracket_closed_cert
  exact h

theorem r177Split_closed : r177Closed r177SplitSigns r177SplitMember := by
  constructor
  · intro B C hB hC
    change B.b13+C.b13= -(B.b24+C.b24) ∧ B.b23+C.b23= -(B.b14+C.b14)
    rw [hB.1,hC.1,hB.2,hC.2,neg_add,neg_add]
    exact ⟨rfl,rfl⟩
  · intro k B hB
    change k*B.b13= -(k*B.b24) ∧ k*B.b23= -(k*B.b14)
    rw [hB.1,hB.2,mul_neg,mul_neg]
    exact ⟨rfl,rfl⟩
  · intro B hB
    change -B.b13= -(-B.b24) ∧ -B.b23= -(-B.b14)
    rw [hB.1,hB.2]
    exact ⟨rfl,rfl⟩
  · intro B C hB hC
    change r177SplitMember (r177SBracket B C)
    rw [r177SplitMember_eq B hB,r177SplitMember_eq C hC,r177Split_bracket_closed]
    exact r177Split_mem _ _ _ _

theorem r177Split_four_span (S : r175Biv → Prop) (hS : r177Closed r177SplitSigns S)
    (h1 : S r175E12) (h2 : S r175E34) (h3 : S (r175Off 𝟙 (-𝟙)))
    (h4 : S (Cliff.addB r175E13 (Cliff.negB r175E24))) (B : r175Biv) (hB : r177SplitMember B) : S B := by
  have hh := hS.plus _ _ (hS.plus _ _ (hS.scale B.b12 _ h1) (hS.scale B.b34 _ h2))
    (hS.plus _ _ (hS.scale B.b14 _ h3) (hS.scale B.b13 _ h4))
  have he : Cliff.addB (Cliff.addB (Cliff.smulB B.b12 r175E12) (Cliff.smulB B.b34 r175E34))
    (Cliff.addB (Cliff.smulB B.b14 (r175Off 𝟙 (-𝟙)))
      (Cliff.smulB B.b13 (Cliff.addB r175E13 (Cliff.negB r175E24))))=B := by
    apply Cliff.biv_ext <;> simp only [Cliff.addB,Cliff.smulB,Cliff.negB,r175E12,r175E34,r175Off,r175E13,r175E24,
      mul_one,mul_zero,add_zero,zero_add,mul_neg,neg_zero,hB.1,hB.2,neg_neg]
  rw [he] at hh
  exact hh

theorem r177Split_generated_conformal (a b d : R175Scalar) (hb : 𝟘 < b) (hd : 𝟘 < d) (B : r175Biv) :
    r177Generated r177SplitSigns r175E12 (r175Second a b (-b) d) B ↔ r177SplitMember B := by
  constructor
  · intro h
    have hL : r177SplitMember r175E12 := by
      constructor <;> (change (𝟘 : R175Scalar)= -𝟘; rw [neg_zero])
    have hM : r177SplitMember (r175Second a b (-b) d) := by
      constructor
      · change (𝟘 : R175Scalar)= -𝟘
        rw [neg_zero]
      · rfl
    exact h r177SplitMember r177Split_closed hL hM
  · intro h S hS hL hM
    obtain ⟨h1,h2,h3,h4⟩ := r177Split_fourGenerators S hS a b d hb hd hL hM
    exact r177Split_four_span S hS h1 h2 h3 h4 B h

theorem r177Split_signFirst_cert : Cliff.checkB
    (r177SignBiv r177SplitPESigns r175PEE12)
    (Cliff.negB (r175PEE12))=true := by decide +kernel

theorem r177Split_signFirst  :
    r177SignBiv r177SplitSigns r175E12 = Cliff.negB (r175E12) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Split_signFirst_cert
  exact h

theorem r177Split_signSecond_cert : Cliff.checkB
    (r177SignBiv r177SplitPESigns (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3)))
    (Cliff.negB (r175PESecond (vv i0) (vv i1) (vv i2) (vv i3)))=true := by decide +kernel

theorem r177Split_signSecond (a b c d : R175Scalar) :
    r177SignBiv r177SplitSigns (r175Second a b c d) = Cliff.negB (r175Second a b c d) := by
  have h := Cliff.eqB_of_check (lookup [a,b,c,d]) r177Split_signSecond_cert
  exact h

theorem r177Generated_negPair (g : R175Coordinates) (X Y B : r175Biv) :
    r177Generated g (Cliff.negB X) (Cliff.negB Y) B ↔ r177Generated g X Y B := by
  constructor
  · intro h S hS hX hY
    exact h S hS (hS.minus _ hX) (hS.minus _ hY)
  · intro h S hS hX hY
    exact h S hS (r177Closed_negNeg g S hS X hX) (r177Closed_negNeg g S hS Y hY)

theorem r177Split_twistedPair_classification (r t s w : R175Scalar)
    (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t)) (B : r175Biv) :
    let M := r175Second (r*t) (r*w) (-(s*t)) (s*w)
    let L' := r177SignBiv r177SplitSigns r175E12
    let M' := r177SignBiv r177SplitSigns M
    (r*r=t*t → (r177Generated r177SplitSigns L' M' B ↔ r177SplitMember B)) ∧
    (TreeR.RApart (r*r + -(t*t)) 𝟘 → r177Generated r177SplitSigns L' M' B) := by
  dsimp only
  rw [r177Split_signFirst,r177Split_signSecond,r177Generated_negPair]
  constructor
  · intro he
    have hh := r176Second_conformal_member r t s w hr ht hs hw hss hww he
    have he' : -(s*t)= -(r*w) := hh.2
    rw [he']
    exact r177Split_generated_conformal _ _ _ (TreeR.mul_pos hr hw) (TreeR.mul_pos hs hw) B
  · intro ha S hS hL hM
    have hdet := r175MixedDet r t s w hss hww
    exact r177Split_sixGenerators S hS _ _ _ _ (TreeR.mul_pos hs hw) (by rw [hdet]; exact ha) hL hM B
theorem r177Split_centralizer_formula_cert : Cliff.checkB
    (r177SPEBracket (Cliff.addB (r175PEE12) (r175PEE34)) (r177Full (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5)))
    (r177Full PE.zero (-((vv i2)+(vv i3))) (-((vv i1)+(vv i4))) (-((vv i1)+(vv i4))) (-((vv i2)+(vv i3))) PE.zero)=true := by decide +kernel

theorem r177Split_centralizer_formula (a b c d e f : R175Scalar) :
    r177SBracket (Cliff.addB (r175E12) (r175E34)) (r177Full a b c d e f) = r177Full 𝟘 (-(c+d)) (-(b+e)) (-(b+e)) (-(c+d)) 𝟘 := by
  have h := Cliff.eqB_of_check (lookup [a,b,c,d,e,f]) r177Split_centralizer_formula_cert
  exact h

theorem r177Split_centralizer_iff (B : r175Biv) :
    r177SBracket (Cliff.addB r175E12 r175E34) B=Cliff.zeroB 𝟘 ↔ r177SplitMember B := by
  cases B with
  | mk a b c d e f =>
    change r177SBracket (Cliff.addB r175E12 r175E34) (r177Full a b c d e f)=Cliff.zeroB 𝟘 ↔
      b= -e ∧ c= -d
    rw [r177Split_centralizer_formula]
    constructor
    · intro h
      have h1 : -(b+e)=𝟘 := congrArg Cliff.Biv.b23 h
      have h2 : -(c+d)=𝟘 := congrArg Cliff.Biv.b13 h
      have h1' := congrArg (fun x : R175Scalar => -x) h1
      have h2' := congrArg (fun x : R175Scalar => -x) h2
      rw [neg_neg,neg_zero,← neg_neg e] at h1'
      rw [neg_neg,neg_zero,← neg_neg d] at h2'
      exact ⟨CRing.eq_of_add_neg_eq_zero h1',CRing.eq_of_add_neg_eq_zero h2'⟩
    · intro h
      simp only [h.1,h.2,neg_add_cancel,neg_zero,r177Full,Cliff.zeroB]

end Rootless
end LocalStar
