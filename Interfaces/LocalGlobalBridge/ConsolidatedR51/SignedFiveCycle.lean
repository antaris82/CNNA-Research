import LocalStar.CliffordShell

open CSR CRing TField TOField

namespace LocalStar.Rootless.R51

abbrev FiveQ := QStar × QStar × QStar × QStar × QStar

def signedCycle (x : FiveQ) : FiveQ :=
  (-x.2.2.2.2, -x.1, x.2.1, x.2.2.1, x.2.2.2.1)

def coordPair (x y : FiveQ) : QStar :=
  x.1*y.1 + (x.2.1*y.2.1 + (x.2.2.1*y.2.2.1 +
    (x.2.2.2.1*y.2.2.2.1 + x.2.2.2.2*y.2.2.2.2)))

theorem signedCycle_fifth (x : FiveQ) :
    signedCycle (signedCycle (signedCycle (signedCycle (signedCycle x)))) = x := by
  rcases x with ⟨a,b,c,d,e⟩
  dsimp only [signedCycle]
  simp only [neg_neg]

theorem signedCycle_preserves_coordPair (x y : FiveQ) :
    coordPair (signedCycle x) (signedCycle y) = coordPair x y := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨A,B,C,D,E⟩
  change (-e)*(-E) + ((-a)*(-A) + (b*B + (c*C + d*D))) =
    a*A + (b*B + (c*C + (d*D + e*E)))
  simp only [neg_mul,mul_neg,neg_neg]
  calc
    e*E + (a*A + (b*B + (c*C + d*D))) =
      (a*A + (b*B + (c*C + d*D))) + e*E := add_comm _ _
    _ = a*A + (b*B + (c*C + (d*D + e*E))) := by
      simp only [add_assoc]

end LocalStar.Rootless.R51

#print axioms LocalStar.Rootless.R51.signedCycle_fifth
#print axioms LocalStar.Rootless.R51.signedCycle_preserves_coordPair
