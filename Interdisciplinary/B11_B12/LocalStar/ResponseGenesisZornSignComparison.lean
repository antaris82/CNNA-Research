module

public import LocalStar.ResponseLorentzB13GramIndependence
public import LocalStar.ZornCarrier

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId

def b21ZornPlusG {S : Type} [Add S] [Mul S] [Neg S]
    (s d x1 x2 x3 : S) : Zorn.Z8 S :=
  ⟨s, x1, x2, x3, x1, x2, x3, d⟩

def b21ZornMinusG {S : Type} [Add S] [Mul S] [Neg S]
    (s d x1 x2 x3 : S) : Zorn.Z8 S :=
  ⟨-s, x1, x2, x3, -x1, -x2, -x3, d⟩

theorem b21_zorn_sign_cert :
    polyCheck
      (Zorn.normG (b21ZornMinusG (Zorn.vv Zorn.i0) (Zorn.vv Zorn.i1) (Zorn.vv Zorn.i2) (Zorn.vv Zorn.i3) (Zorn.vv Zorn.i4)))
      (-Zorn.normG (b21ZornPlusG (Zorn.vv Zorn.i0) (Zorn.vv Zorn.i1) (Zorn.vv Zorn.i2) (Zorn.vv Zorn.i3) (Zorn.vv Zorn.i4))) = true := by
  decide +kernel

theorem b21_zorn_sign (s d x1 x2 x3 : QStar) :
    Zorn.normG (b21ZornMinusG s d x1 x2 x3) =
      -Zorn.normG (b21ZornPlusG s d x1 x2 x3) := by
  have h := polyCheck_sound (lookup [s, d, x1, x2, x3]) b21_zorn_sign_cert
  change Zorn.normG (b21ZornMinusG s d x1 x2 x3) =
    -Zorn.normG (b21ZornPlusG s d x1 x2 x3) at h
  exact h

def b21ZornLorentzPlus (s x1 x2 x3 : QStar) : Zorn.Z4 :=
  Zorn.ofZ8 (b21ZornPlusG s ((𝟙 + a3Quarter) * s) x1 x2 x3)

def b21ZornLorentzMinus (s x1 x2 x3 : QStar) : Zorn.Z4 :=
  Zorn.ofZ8 (b21ZornMinusG s ((𝟙 + a3Quarter) * s) x1 x2 x3)

def b21LorentzQuadratic (s x1 x2 x3 : QStar) : QStar :=
  s * ((𝟙 + a3Quarter) * s) +
    -Zorn.dot3 x1 x2 x3 x1 x2 x3

theorem b21_zorn_plus_norm (s x1 x2 x3 : QStar) :
    Zorn.normZ (b21ZornLorentzPlus s x1 x2 x3) =
      b21LorentzQuadratic s x1 x2 x3 := by
  unfold b21ZornLorentzPlus
  rw [Zorn.normZ_coord, Zorn.toZ8_ofZ8]
  rfl

theorem b21_zorn_minus_norm (s x1 x2 x3 : QStar) :
    Zorn.normZ (b21ZornLorentzMinus s x1 x2 x3) =
      -b21LorentzQuadratic s x1 x2 x3 := by
  unfold b21ZornLorentzMinus
  rw [Zorn.normZ_coord, Zorn.toZ8_ofZ8]
  have hs := b21_zorn_sign s ((𝟙 + a3Quarter) * s) x1 x2 x3
  calc
    Zorn.normG (b21ZornMinusG s ((𝟙 + a3Quarter) * s) x1 x2 x3) =
        -Zorn.normG (b21ZornPlusG s ((𝟙 + a3Quarter) * s) x1 x2 x3) := hs
    _ = -b21LorentzQuadratic s x1 x2 x3 := by rfl

end PLie
end LocalStar
