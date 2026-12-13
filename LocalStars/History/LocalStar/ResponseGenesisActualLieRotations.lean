module

public import LocalStar.ResponseGenesisActualFrameRead
public import LocalStar.ResponseGenesisLieBivectorAlgebra

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b22gSymHalf : PE := vv i0
def b22gSymD1 : PE := vv i1

def b22gSymB1 : Cliff.Biv PE :=
  ⟨-b22gSymHalf, -b22gSymHalf, PE.zero, -b22gSymHalf, PE.zero, PE.zero⟩

def b22gSymB2 : Cliff.Biv PE :=
  ⟨-b22gSymHalf, b22gSymHalf, PE.zero, b22gSymHalf, PE.zero, PE.zero⟩

def b22gSymB3 : Cliff.Biv PE :=
  ⟨b22gSymHalf, -b22gSymHalf, PE.zero, b22gSymHalf, PE.zero, PE.zero⟩

def b22gSymBracket (B C : Cliff.Biv PE) : Cliff.Biv PE :=
  Cliff.bbrG b22gSymD1 (-PE.one) (-PE.one) (-PE.one) B C

def b22gSymRotFactor : PE :=
  ((b22gSymHalf + b22gSymHalf) * b22gSymHalf) * b22gSymD1

def b22gSymRot12 : Cliff.Biv PE :=
  ⟨PE.zero, PE.zero, b22gSymRotFactor, PE.zero, b22gSymRotFactor, PE.zero⟩

def b22gSymRot13 : Cliff.Biv PE :=
  ⟨PE.zero, PE.zero, -b22gSymRotFactor, PE.zero, PE.zero, b22gSymRotFactor⟩

def b22gSymRot23 : Cliff.Biv PE :=
  ⟨PE.zero, PE.zero, PE.zero, PE.zero, b22gSymRotFactor, -b22gSymRotFactor⟩

theorem b22g_rot12_cert :
    Cliff.checkB (b22gSymBracket b22gSymB1 b22gSymB2) b22gSymRot12 = true := by
  decide +kernel

theorem b22g_rot13_cert :
    Cliff.checkB (b22gSymBracket b22gSymB1 b22gSymB3) b22gSymRot13 = true := by
  decide +kernel

theorem b22g_rot23_cert :
    Cliff.checkB (b22gSymBracket b22gSymB2 b22gSymB3) b22gSymRot23 = true := by
  decide +kernel

def b22gRotFactor : QStar :=
  ((hf + hf) * hf) * b21LorentzD1

theorem b22g_rot12_coordinates :
    b22Rot12 = ⟨𝟘, 𝟘, b22gRotFactor, 𝟘, b22gRotFactor, 𝟘⟩ := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [hf, b21LorentzD1]) b22g_rot12_cert
  change b22Rot12 =
    ⟨𝟘, 𝟘, ((hf + hf) * hf) * b21LorentzD1,
     𝟘, ((hf + hf) * hf) * b21LorentzD1, 𝟘⟩ at h
  exact h

theorem b22g_rot13_coordinates :
    b22Rot13 = ⟨𝟘, 𝟘, -b22gRotFactor, 𝟘, 𝟘, b22gRotFactor⟩ := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [hf, b21LorentzD1]) b22g_rot13_cert
  change b22Rot13 =
    ⟨𝟘, 𝟘, -(((hf + hf) * hf) * b21LorentzD1),
     𝟘, 𝟘, ((hf + hf) * hf) * b21LorentzD1⟩ at h
  exact h

theorem b22g_rot23_coordinates :
    b22Rot23 = ⟨𝟘, 𝟘, 𝟘, 𝟘, b22gRotFactor, -b22gRotFactor⟩ := by
  have h := Cliff.eqB_of_check (K := QStar)
    (lookup [hf, b21LorentzD1]) b22g_rot23_cert
  change b22Rot23 =
    ⟨𝟘, 𝟘, 𝟘, 𝟘,
     ((hf + hf) * hf) * b21LorentzD1,
     -(((hf + hf) * hf) * b21LorentzD1)⟩ at h
  exact h

def b22gFrameBracket (i j : Child four) (v : Cliff.V4 QStar) : Cliff.V4 QStar :=
  Cliff.addV4
    (b22ActualResponseFrame i (b22ActualResponseFrame j v))
    (Cliff.negV4
      (b22ActualResponseFrame j (b22ActualResponseFrame i v)))

theorem b22g_actual_frame_bracket (i j : Child four) (v : Cliff.V4 QStar) :
    b22gFrameBracket i j v =
      Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
        (Cliff.bbrG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
          (b22ResponseBiv i) (b22ResponseBiv j)) v := by
  have hresponse (k : Child four) (w : Cliff.V4 QStar) :
      b22ActualResponseFrame k w =
        Cliff.actG b21LorentzD1 b21LorentzD2
          b21LorentzD3 b21LorentzD4 (b22ResponseBiv k) w :=
    b22_actual_response_biv k w
  unfold b22gFrameBracket
  rw [hresponse i (b22ActualResponseFrame j v),
      hresponse j (b22ActualResponseFrame i v),
      hresponse j v,
      hresponse i v]
  exact (b22_candidate_bracket i j v).symm

end PLie
end LocalStar
