module

public import LocalStar.ResponseGenesisLieFrame

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b22IsBoost (B : Cliff.Biv QStar) : Prop :=
  B.b23 = 𝟘 ∧ B.b24 = 𝟘 ∧ B.b34 = 𝟘

def b22IsRotation (B : Cliff.Biv QStar) : Prop :=
  B.b12 = 𝟘 ∧ B.b13 = 𝟘 ∧ B.b14 = 𝟘

theorem b22_boost1 : b22IsBoost b22Biv1 := ⟨rfl, rfl, rfl⟩
theorem b22_boost2 : b22IsBoost b22Biv2 := ⟨rfl, rfl, rfl⟩
theorem b22_boost3 : b22IsBoost b22Biv3 := ⟨rfl, rfl, rfl⟩
theorem b22_boost4 : b22IsBoost b22Biv4 := ⟨rfl, rfl, rfl⟩

theorem b22_boost_bracket_rotation (B C : Cliff.Biv QStar)
    (hB : b22IsBoost B) (hC : b22IsBoost C) :
    b22IsRotation
      (Cliff.bbrG b21LorentzD1 b21LorentzD2
        b21LorentzD3 b21LorentzD4 B C) := by
  rcases hB with ⟨hB23, hB24, hB34⟩
  rcases hC with ⟨hC23, hC24, hC34⟩
  unfold b22IsRotation
  constructor
  · change (B.b23 * C.b13 + -(B.b13 * C.b23)) * b21LorentzD3 +
        (B.b24 * C.b14 + -(B.b14 * C.b24)) * b21LorentzD4 = 𝟘
    rw [hB23, hC23, hB24, hC24]
    simp only [zero_mul, mul_zero, neg_zero, add_zero]
  constructor
  · change (B.b12 * C.b23 + -(B.b23 * C.b12)) * b21LorentzD2 +
        (B.b34 * C.b14 + -(B.b14 * C.b34)) * b21LorentzD4 = 𝟘
    rw [hB23, hC23, hB34, hC34]
    simp only [zero_mul, mul_zero, neg_zero, add_zero]
  · change (B.b12 * C.b24 + -(B.b24 * C.b12)) * b21LorentzD2 +
        (B.b13 * C.b34 + -(B.b34 * C.b13)) * b21LorentzD3 = 𝟘
    rw [hB24, hC24, hB34, hC34]
    simp only [zero_mul, mul_zero, neg_zero, add_zero]

def b22Rot12 : Cliff.Biv QStar :=
  Cliff.bbrG b21LorentzD1 b21LorentzD2
    b21LorentzD3 b21LorentzD4 b22Biv1 b22Biv2

def b22Rot13 : Cliff.Biv QStar :=
  Cliff.bbrG b21LorentzD1 b21LorentzD2
    b21LorentzD3 b21LorentzD4 b22Biv1 b22Biv3

def b22Rot23 : Cliff.Biv QStar :=
  Cliff.bbrG b21LorentzD1 b21LorentzD2
    b21LorentzD3 b21LorentzD4 b22Biv2 b22Biv3

theorem b22_rot12_spatial : b22IsRotation b22Rot12 :=
  b22_boost_bracket_rotation b22Biv1 b22Biv2 b22_boost1 b22_boost2

theorem b22_rot13_spatial : b22IsRotation b22Rot13 :=
  b22_boost_bracket_rotation b22Biv1 b22Biv3 b22_boost1 b22_boost3

theorem b22_rot23_spatial : b22IsRotation b22Rot23 :=
  b22_boost_bracket_rotation b22Biv2 b22Biv3 b22_boost2 b22_boost3

theorem b22_candidate_skew (i : Child four) :
    Cliff.SkewV b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4
      (b21LorentzBivAction (b22ResponseBiv i)) :=
  b21_lorentz_biv_skew _

theorem b22_candidate_bracket (i j : Child four) (v : Cliff.V4 QStar) :
    Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (Cliff.bbrG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
        (b22ResponseBiv i) (b22ResponseBiv j)) v =
      Cliff.addV4
        (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
          (b22ResponseBiv i)
          (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
            (b22ResponseBiv j) v))
        (Cliff.negV4
          (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
            (b22ResponseBiv j)
            (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
              (b22ResponseBiv i) v))) :=
  b21_lorentz_biv_bracket _ _ _

end PLie
end LocalStar
