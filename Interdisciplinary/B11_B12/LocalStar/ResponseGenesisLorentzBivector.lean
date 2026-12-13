module

public import LocalStar.ResponseLorentzB13GramIndependence
public import LocalStar.CliffordBivectorLie

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

abbrev b21LorentzD1 : QStar := b13xDiagonal q1
abbrev b21LorentzD2 : QStar := b13xDiagonal q2
abbrev b21LorentzD3 : QStar := b13xDiagonal q3
abbrev b21LorentzD4 : QStar := b13xDiagonal q4

def b21LorentzBivAction (B : Cliff.Biv QStar) : Cliff.LinV :=
  Cliff.actL b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B

theorem b21_lorentz_biv_skew (B : Cliff.Biv QStar) :
    Cliff.SkewV b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (b21LorentzBivAction B) :=
  Cliff.actL_skew _ _ _ _ B

theorem b21_lorentz_biv_bijective :
    (∀ B, Cliff.SkewV b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 (b21LorentzBivAction B)) ∧
    (∀ B C, b21LorentzBivAction B = b21LorentzBivAction C → B = C) ∧
    (∀ N : Cliff.LinV,
      Cliff.SkewV b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 N →
      ∃ B, b21LorentzBivAction B = N) :=
  Cliff.actL_bijective _ _ _ _
    (b13y_diagonal_ne_zero q1)
    (b13y_diagonal_ne_zero q2)
    (b13y_diagonal_ne_zero q3)
    (b13y_diagonal_ne_zero q4)

theorem b21_lorentz_biv_bracket (B C : Cliff.Biv QStar)
    (v : Cliff.V4 QStar) :
    Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4
      (Cliff.bbrG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B C) v =
      Cliff.addV4
        (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B
          (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 C v))
        (Cliff.negV4
          (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 C
            (Cliff.actG b21LorentzD1 b21LorentzD2 b21LorentzD3 b21LorentzD4 B v))) :=
  Cliff.actG_bbr _ _ _ _ B C v

end PLie
end LocalStar
