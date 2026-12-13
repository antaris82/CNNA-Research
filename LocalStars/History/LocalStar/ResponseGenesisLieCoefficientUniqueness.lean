module

public import LocalStar.ResponseGenesisLieBasisReconstruction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open Zorn PolyId

section Formulas
variable {S : Type} [Add S] [Mul S] [Neg S]

def b22iSixFormula (z h r : S) (c : Cliff.Biv S) : Cliff.Biv S :=
  Cliff.addB
    (Cliff.addB
      (Cliff.addB
        (Cliff.smulB c.b12 ⟨-h, -h, z, -h, z, z⟩)
        (Cliff.smulB c.b13 ⟨-h, h, z, h, z, z⟩))
      (Cliff.smulB c.b23 ⟨h, -h, z, h, z, z⟩))
    (Cliff.addB
      (Cliff.addB
        (Cliff.smulB c.b14 ⟨z, z, r, z, r, z⟩)
        (Cliff.smulB c.b24 ⟨z, z, -r, z, z, r⟩))
      (Cliff.smulB c.b34 ⟨z, z, z, z, r, -r⟩))

end Formulas

section DecodeFormula
variable {S : Type} [Add S] [Neg S]

def b22iRawDecode (B : Cliff.Biv S) : Cliff.Biv S :=
  ⟨-(B.b12 + B.b13), -B.b12 + B.b14, -B.b13 + B.b14,
   (B.b23 + B.b24) + B.b34,
   (-B.b23 + B.b24) + B.b34,
   (-B.b23 + B.b24) + -B.b34⟩

end DecodeFormula

def b22iPolyHalf : PE := vv i6
def b22iPolyRot : PE := vv i7

theorem b22i_decoder_cert :
    Cliff.checkB
      (b22iRawDecode
        (b22iSixFormula PE.zero b22iPolyHalf b22iPolyRot Cliff.sB))
      ⟨(b22iPolyHalf + b22iPolyHalf) * Cliff.sB.b12,
       (b22iPolyHalf + b22iPolyHalf) * Cliff.sB.b13,
       (b22iPolyHalf + b22iPolyHalf) * Cliff.sB.b23,
       (b22iPolyRot + b22iPolyRot) * Cliff.sB.b14,
       (b22iPolyRot + b22iPolyRot) * Cliff.sB.b24,
       (b22iPolyRot + b22iPolyRot) * Cliff.sB.b34⟩ = true := by
  decide +kernel

def b22iSixSum (c : Cliff.Biv QStar) : Cliff.Biv QStar :=
  Cliff.addB
    (Cliff.addB
      (Cliff.addB
        (Cliff.smulB c.b12 b22Biv1)
        (Cliff.smulB c.b13 b22Biv2))
      (Cliff.smulB c.b23 b22Biv3))
    (Cliff.addB
      (Cliff.addB
        (Cliff.smulB c.b14 b22Rot12)
        (Cliff.smulB c.b24 b22Rot13))
      (Cliff.smulB c.b34 b22Rot23))

theorem b22i_six_formula (c : Cliff.Biv QStar) :
    b22iSixSum c = b22iSixFormula (𝟘 : QStar) hf b22gRotFactor c := by
  unfold b22iSixSum b22iSixFormula
  rw [b22g_rot12_coordinates, b22g_rot13_coordinates,
    b22g_rot23_coordinates]
  rfl

theorem b22i_raw_decode_six (c : Cliff.Biv QStar) :
    b22iRawDecode (b22iSixSum c) =
      ⟨(hf + hf) * c.b12, (hf + hf) * c.b13,
       (hf + hf) * c.b23,
       (b22gRotFactor + b22gRotFactor) * c.b14,
       (b22gRotFactor + b22gRotFactor) * c.b24,
       (b22gRotFactor + b22gRotFactor) * c.b34⟩ := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [c.b12, c.b13, c.b23, c.b14, c.b24, c.b34,
      hf, b22gRotFactor]) b22i_decoder_cert
  change
    b22iRawDecode (b22iSixFormula (𝟘 : QStar) hf b22gRotFactor c) =
      ⟨(hf + hf) * c.b12, (hf + hf) * c.b13,
       (hf + hf) * c.b23,
       (b22gRotFactor + b22gRotFactor) * c.b14,
       (b22gRotFactor + b22gRotFactor) * c.b24,
       (b22gRotFactor + b22gRotFactor) * c.b34⟩ at h
  rw [b22i_six_formula]
  exact h

def b22iDecode (B : Cliff.Biv QStar) : Cliff.Biv QStar :=
  ⟨(b22iRawDecode B).b12,
   (b22iRawDecode B).b13,
   (b22iRawDecode B).b23,
   inv b21LorentzD1 * (b22iRawDecode B).b14,
   inv b21LorentzD1 * (b22iRawDecode B).b24,
   inv b21LorentzD1 * (b22iRawDecode B).b34⟩

theorem b22i_decode_six (c : Cliff.Biv QStar) :
    b22iDecode (b22iSixSum c) = c := by
  unfold b22iDecode
  rw [b22i_raw_decode_six]
  apply Cliff.biv_ext
  · change (hf + hf) * c.b12 = c.b12
    rw [b22h_twice_half, one_mul]
  · change (hf + hf) * c.b13 = c.b13
    rw [b22h_twice_half, one_mul]
  · change (hf + hf) * c.b23 = c.b23
    rw [b22h_twice_half, one_mul]
  · change inv b21LorentzD1 *
      ((b22gRotFactor + b22gRotFactor) * c.b14) = c.b14
    exact b22h_inv_rot_cancel _
  · change inv b21LorentzD1 *
      ((b22gRotFactor + b22gRotFactor) * c.b24) = c.b24
    exact b22h_inv_rot_cancel _
  · change inv b21LorentzD1 *
      ((b22gRotFactor + b22gRotFactor) * c.b34) = c.b34
    exact b22h_inv_rot_cancel _

theorem b22i_six_coeff_unique (c d : Cliff.Biv QStar)
    (h : b22iSixSum c = b22iSixSum d) : c = d := by
  have hd := congrArg b22iDecode h
  rw [b22i_decode_six, b22i_decode_six] at hd
  exact hd

end PLie
end LocalStar
